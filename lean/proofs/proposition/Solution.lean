import Target

open SimpleGraph

universe u

private instance LogConcavity.liftOfNat (n : ℕ) [OfNat (Fin 9) n] :
    OfNat (ULift.{u} (Fin 9)) n :=
  ⟨ULift.up (OfNat.ofNat n)⟩

private def LogConcavity.IsUnicyclic {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧
    ∀ (w : V) (q : G.Walk w w), q.IsCycle → q.edgeSet = p.edgeSet

private def LogConcavity.edges : Finset (Sym2 ((ULift.{u} (Fin 9)))) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 6), s(0, 7), s(3, 8)}

private def LogConcavity.graph : SimpleGraph (ULift.{u} (Fin 9)) :=
  SimpleGraph.fromEdgeSet (LogConcavity.edges.{u} : Set _)

private instance LogConcavity.decAdj : DecidableRel LogConcavity.graph.{u}.Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ LogConcavity.edges.{u} ∧ u ≠ v))

private def LogConcavity.cycle : LogConcavity.graph.{u}.Walk 0 0 :=
  .cons (v := 1) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (by decide) .nil

private def LogConcavity.edgeNeighbors (F : Finset (Sym2 ((ULift.{u} (Fin 9))))) (v : (ULift.{u} (Fin 9))) : Finset ((ULift.{u} (Fin 9))) :=
  Finset.univ.filter fun w => s(v, w) ∈ F

private theorem LogConcavity.unique_cycle_edges  :
    ∀ F : ↥((LogConcavity.edges.{u}).powerset), F.val.Nonempty →
      (∀ v : (ULift.{u} (Fin 9)), (LogConcavity.edgeNeighbors.{u} F.val v).Nonempty →
        (LogConcavity.edgeNeighbors.{u} F.val v).card = 2) →
      F.val = (LogConcavity.cycle.{u}).edges.toFinset := by
  decide +kernel

private theorem LogConcavity.graph_unicyclic  :
    LogConcavity.IsUnicyclic (LogConcavity.graph.{u}) := by
  let c := LogConcavity.cycle.{u}
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, ?_, ?_⟩
    · change (LogConcavity.cycle.{u}).edges.Nodup
      decide +kernel
    · intro h
      have he := congrArg (fun p : (LogConcavity.graph.{u}).Walk 0 0 => p.length) h
      change (6 : ℕ) = 0 at he
      omega
    · change (LogConcavity.cycle.{u}).support.tail.Nodup
      decide +kernel
  have hconn : (LogConcavity.graph.{u}).Connected := by
    decide +kernel
  refine ⟨hconn, 0, c, hc, ?_⟩
  intro w q hq
  have hsub : q.edges.toFinset ⊆ LogConcavity.edges.{u} := by
    intro e he
    have he' := q.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [LogConcavity.graph, SimpleGraph.edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hne : q.edges.toFinset.Nonempty := by
    cases h : q.edges with
    | nil => exact (hq.not_nil (Walk.edges_eq_nil.mp h)).elim
    | cons e es => exact ⟨e, by simp⟩
  have hdeg (v : (ULift.{u} (Fin 9))) (hv : (LogConcavity.edgeNeighbors.{u} q.edges.toFinset v).Nonempty) :
      (LogConcavity.edgeNeighbors.{u} q.edges.toFinset v).card = 2 := by
    have hn : (LogConcavity.edgeNeighbors.{u} q.edges.toFinset v : Set ((ULift.{u} (Fin 9)))) =
        q.toSubgraph.neighborSet v := by
      ext z
      simp only [Finset.mem_coe, LogConcavity.edgeNeighbors, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_toFinset, SimpleGraph.Subgraph.mem_neighborSet,
        Walk.adj_toSubgraph_iff_mem_edges]
    obtain ⟨z, hz⟩ := hv
    have hz' : q.toSubgraph.Adj v z := by
      change z ∈ q.toSubgraph.neighborSet v
      rw [← hn]
      exact hz
    have hs : v ∈ q.support :=
      (q.mem_verts_toSubgraph).mp (q.toSubgraph.edge_vert hz')
    rw [← Set.ncard_coe_finset, hn]
    exact hq.ncard_neighborSet_toSubgraph_eq_two hs
  have h := LogConcavity.unique_cycle_edges.{u}
    ⟨q.edges.toFinset, Finset.mem_powerset.mpr hsub⟩ hne hdeg
  ext e
  change e ∈ q.edges ↔ e ∈ c.edges
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp h e

private def LogConcavity.Step {V : Type*} (G : SimpleGraph V)
    (colored updated : Set V) : Prop :=
  ∃ u v : V, u ∈ colored ∧ v ∉ colored ∧ G.Adj u v ∧
    (∀ w : V, G.Adj u w → w ∉ colored → w = v) ∧ updated = insert v colored

private def LogConcavity.Fort {V : Type*} [Fintype V] (G : SimpleGraph V)
    (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ u v : V, u ∉ F → v ∈ F → G.Adj u v →
    ∃ w : V, w ∈ F ∧ G.Adj u w ∧ w ≠ v

private instance LogConcavity.decFort {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    Decidable (LogConcavity.Fort G F) := by
  unfold LogConcavity.Fort
  infer_instance

private theorem LogConcavity.avoids_of_step {V : Type*} [Fintype V]
    {G : SimpleGraph V} {F : Finset V} (hF : LogConcavity.Fort G F)
    {B C : Set V} (hB : ∀ w ∈ F, w ∉ B) (h : LogConcavity.Step G B C) :
    ∀ w ∈ F, w ∉ C := by
  obtain ⟨u, v, hu, _, huv, hforce, rfl⟩ := h
  have huF : u ∉ F := fun h => hB u h hu
  have hvF : v ∉ F := by
    intro hv
    obtain ⟨w, hw, huw, hne⟩ := hF.2 u v huF hv huv
    exact hne (hforce w huw (hB w hw))
  intro w hw hwC
  rcases Set.mem_insert_iff.mp hwC with rfl | hwB
  · exact hvF hw
  · exact hB w hw hwB

private theorem LogConcavity.avoids_of_reachable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {F : Finset V} (hF : LogConcavity.Fort G F)
    {B C : Set V} (hB : ∀ w ∈ F, w ∉ B)
    (h : Relation.ReflTransGen (LogConcavity.Step G) B C) : ∀ w ∈ F, w ∉ C := by
  induction h with
  | refl => exact hB
  | tail _ hstep ih => exact LogConcavity.avoids_of_step hF ih hstep

private theorem LogConcavity.exists_disjoint_fort {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V)
    (h : ¬ Relation.ReflTransGen (LogConcavity.Step G) (S : Set V) Set.univ) :
    ∃ F : Finset V, LogConcavity.Fort G F ∧ Disjoint S F := by
  classical
  let reached : Finset (Finset V) := Finset.univ.filter fun T : Finset V =>
    Relation.ReflTransGen (LogConcavity.Step G) (S : Set V) (T : Set V)
  have hreached (T : Finset V) : T ∈ reached ↔
      Relation.ReflTransGen (LogConcavity.Step G) (S : Set V) (T : Set V) := by
    simp [reached]
  obtain ⟨T, hT, hmax⟩ := reached.exists_max_image Finset.card
    ⟨S, (hreached S).mpr .refl⟩
  have hST : S ⊆ T := by
    have ht := (hreached T).mp hT
    have inc : ∀ B : Set V,
        Relation.ReflTransGen (LogConcavity.Step G) (S : Set V) B →
        (S : Set V) ⊆ B := by
      intro B hb
      induction hb with
      | refl => exact Set.Subset.rfl
      | tail _ step ih =>
        obtain ⟨_, v, _, _, _, _, rfl⟩ := step
        exact ih.trans (Set.subset_insert v _)
    exact inc _ ht
  refine ⟨Tᶜ, ⟨?_, ?_⟩, Finset.disjoint_left.mpr ?_⟩
  · by_contra hn
    have he : T = Finset.univ := by simpa [Finset.not_nonempty_iff_eq_empty] using hn
    apply h
    simpa only [he, Finset.coe_univ] using (hreached T).mp hT
  · intro u v hu hv huv
    have huT : u ∈ T := by simpa using hu
    have hvT : v ∉ T := by simpa using hv
    by_contra hn
    have hstep : LogConcavity.Step G (T : Set V) ((insert v T : Finset V) : Set V) := by
      refine ⟨u, v, huT, hvT, huv, ?_, Finset.coe_insert _ _⟩
      intro w huw hw
      by_contra hwv
      exact hn ⟨w, Finset.mem_compl.mpr hw, huw, hwv⟩
    have hi := hmax _ ((hreached _).mpr ((hreached T).mp hT |>.tail hstep))
    rw [Finset.card_insert_of_notMem hvT] at hi
    omega
  · intro w hw hwF
    exact (Finset.mem_compl.mp hwF) (hST hw)

private def LogConcavity.forts : Finset (Finset ((ULift.{u} (Fin 9)))) :=
  {{6, 7}, {1, 2, 4, 5}, {1, 2, 6, 8}, {1, 2, 7, 8}, {1, 3, 5, 8},
   {4, 5, 6, 8}, {4, 5, 7, 8}}

private theorem LogConcavity.forts_valid :
    ∀ F : ↥LogConcavity.forts.{u}, LogConcavity.Fort LogConcavity.graph.{u} F.val := by
  decide +kernel

private theorem LogConcavity.forts_cover :
    ∀ F : Finset ((ULift.{u} (Fin 9))), LogConcavity.Fort LogConcavity.graph.{u} F →
      ∃ H : ↥LogConcavity.forts.{u}, H.val ⊆ F := by
  decide +kernel

private def LogConcavity.Hits (S : Finset ((ULift.{u} (Fin 9)))) : Prop :=
  ∀ F : ↥LogConcavity.forts.{u}, ¬ Disjoint S F.val

private instance LogConcavity.decHits (S : Finset ((ULift.{u} (Fin 9)))) : Decidable (LogConcavity.Hits.{u} S) := by
  unfold LogConcavity.Hits
  infer_instance

private theorem LogConcavity.reaches_iff_hits (S : Finset ((ULift.{u} (Fin 9)))) :
    Relation.ReflTransGen (LogConcavity.Step LogConcavity.graph.{u}) (S : Set ((ULift.{u} (Fin 9)))) Set.univ ↔
      LogConcavity.Hits.{u} S := by
  classical
  constructor
  · intro h F hd
    obtain ⟨w, hw⟩ := (LogConcavity.forts_valid.{u} F).1
    have hav := LogConcavity.avoids_of_reachable (LogConcavity.forts_valid.{u} F)
      (fun v hv hvS => Finset.disjoint_left.mp hd hvS hv) h
    exact hav w hw (Set.mem_univ _)
  · intro hh
    by_contra h
    obtain ⟨F, hF, hd⟩ := LogConcavity.exists_disjoint_fort LogConcavity.graph.{u} S h
    obtain ⟨H, hH⟩ := LogConcavity.forts_cover.{u} F hF
    exact hh H (Finset.disjoint_of_subset_right hH hd)

private def LogConcavity.count (k : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset ((ULift.{u} (Fin 9))) =>
    S.card = k ∧ (LogConcavity.graph.{u}.induce (S : Set ((ULift.{u} (Fin 9))))).Connected ∧
      LogConcavity.Hits.{u} S).card

private theorem LogConcavity.counts :
    LogConcavity.count.{u} 4 = 4 ∧ LogConcavity.count.{u} 5 = 7 ∧ LogConcavity.count.{u} 6 = 18 := by
  decide +kernel

private noncomputable def LogConcavity.coeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  let forceStep : Set V → Set V → Prop := fun colored updated =>
    ∃ (u v : V), u ∈ colored ∧ v ∉ colored ∧ G.Adj u v ∧
      (∀ w : V, G.Adj u w → w ∉ colored → w = v) ∧
      updated = insert v colored
  exact (Finset.univ.filter fun S : Finset V =>
    S.card = k ∧ (G.induce (S : Set V)).Connected ∧
      Relation.ReflTransGen forceStep (S : Set V) Set.univ).card

private theorem LogConcavity.coeff_eq_count (k : ℕ) :
    LogConcavity.coeff LogConcavity.graph.{u} k = LogConcavity.count.{u} k := by
  unfold LogConcavity.coeff LogConcavity.count
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    LogConcavity.reaches_iff_hits.{u} S

private def LogConcavity.statement : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ (start : V) (cycle : G.Walk start start), cycle.IsCycle ∧
      ∀ (otherStart : V) (otherCycle : G.Walk otherStart otherStart),
        otherCycle.IsCycle → otherCycle.edgeSet = cycle.edgeSet) →
    ∀ k : ℕ, LogConcavity.coeff G k * LogConcavity.coeff G (k + 2) ≤
      LogConcavity.coeff G (k + 1) ^ 2

private theorem LogConcavity.statement_eq : wishpool_target_prop.{u} = LogConcavity.statement.{u} := by
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop.{u} := by
  rw [LogConcavity.statement_eq]
  intro h
  have hm := h ((ULift.{u} (Fin 9))) LogConcavity.graph.{u} LogConcavity.graph_unicyclic.{u}.1
    LogConcavity.graph_unicyclic.{u}.2 4
  have h4 := (LogConcavity.coeff_eq_count.{u} 4).trans LogConcavity.counts.{u}.1
  have h5 := (LogConcavity.coeff_eq_count.{u} 5).trans LogConcavity.counts.{u}.2.1
  have h6 := (LogConcavity.coeff_eq_count.{u} 6).trans LogConcavity.counts.{u}.2.2
  rw [show 4 + 2 = 6 by decide, show 4 + 1 = 5 by decide, h4, h5, h6] at hm
  norm_num at hm
