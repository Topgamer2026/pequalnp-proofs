import Mathlib

theorem PEqualNP.Outside.L_lib_408 : ∀ (rows cols pairs names messages : ℕ)
    (Y : Fin rows → Fin pairs → Bool → Fin names)
    (pass : Fin names → Bool) (col : Fin cols → Fin pairs → Bool → Bool)
    (pick : Fin rows → Fin pairs → Bool) (tag : Fin rows → Fin messages),
  let edge := fun (r : Fin rows) (c : Fin cols) =>
    ∃ (z : Fin pairs) (p : Bool), pass (Y r z p) = true ∧ col c z p = true
  let base := fun (r : Fin rows) (c : Fin cols) =>
    ∃ z : Fin pairs, pass (Y r z (pick r z)) = true ∧ col c z (pick r z) = true
  let available := fun (r : Fin rows) (c : Fin cols) =>
    ((Finset.univ : Finset (Fin pairs)).filter
      (fun ctx => col c ctx (!(pick r ctx)) = true)).image
      (fun keyPair => Y r keyPair (pick r keyPair))
  (∃ lookup : Fin messages → Fin names → Bool,
    ∀ (row : Fin rows) (column : Fin cols),
      (base row column ∨ ∃ y ∈ available row column, lookup (tag row) y = true) ↔
        edge row column) ↔
  ∀ (r₀ : Fin rows) (c₀ : Fin cols), edge r₀ c₀ → ¬base r₀ c₀ →
    ∀ bad : Finset (Fin rows × Fin cols), bad.card ≤ (available r₀ c₀).card →
      (∀ cell ∈ bad, ¬edge cell.1 cell.2) →
      (∀ symbol ∈ available r₀ c₀,
        ∃ blocker ∈ bad, symbol ∈ available blocker.1 blocker.2) →
      ∃ separated ∈ bad, tag separated.1 ≠ tag r₀ := by
  intro rows cols pairs names messages Y pass col pick tag edge base available
  classical
  constructor
  · -- forward: a shared lookup gives the separating condition
    intro hLHS r₀ c₀ hedge hbase bad hcard hnonedge hcover
    obtain ⟨lookup, hlookup⟩ := hLHS
    have hr : base r₀ c₀ ∨ ∃ y ∈ available r₀ c₀, lookup (tag r₀) y = true :=
      (hlookup r₀ c₀).mpr hedge
    rcases hr with hb | ⟨y, hy, hly⟩
    · exact absurd hb hbase
    · obtain ⟨⟨br, bc⟩, hblocker, hyb⟩ := hcover y hy
      by_contra hnot
      push_neg at hnot
      have htag : tag br = tag r₀ := hnot (br, bc) hblocker
      have hnonedge_bc : ¬ edge br bc := hnonedge (br, bc) hblocker
      apply hnonedge_bc
      apply (hlookup br bc).mp
      apply Or.inr
      refine ⟨y, hyb, ?_⟩
      rw [htag]
      exact hly
  · -- backward: the separating condition lets us build a shared lookup
    intro hRHS
    set nonedge : Finset (Fin rows × Fin cols) :=
      Finset.univ.filter (fun cell => ¬ edge cell.1 cell.2) with hnonedge
    set forbidden : Fin messages → Finset (Fin names) := fun t =>
      (nonedge.filter (fun cell => tag cell.1 = t)).biUnion
        (fun cell => available cell.1 cell.2) with hforbidden
    let lookup : Fin messages → Fin names → Bool := fun t y => decide (y ∉ forbidden t)
    have hnonedge_edge : ∀ cell : Fin rows × Fin cols, cell ∈ nonedge ↔ ¬ edge cell.1 cell.2 := by
      intro cell
      simp [nonedge, Finset.mem_filter]
    have hforbidden_mem : ∀ (t : Fin messages) (y : Fin names), y ∈ forbidden t ↔
        ∃ cell, cell ∈ nonedge ∧ tag cell.1 = t ∧ y ∈ available cell.1 cell.2 := by
      intro t y
      simp only [forbidden, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨cell, ⟨hcn, hct⟩, hyc⟩
        exact ⟨cell, hcn, hct, hyc⟩
      · rintro ⟨cell, hcn, hct, hyc⟩
        exact ⟨cell, ⟨hcn, hct⟩, hyc⟩
    have hlookup_true : ∀ (t : Fin messages) (y : Fin names), lookup t y = true ↔ y ∉ forbidden t := by
      intro t y
      simp only [lookup]
      simp
    have hbase_edge : ∀ (r : Fin rows) (c : Fin cols), base r c → edge r c := by
      intro r c hb
      rcases hb with ⟨z, h1, h2⟩
      exact ⟨z, pick r z, h1, h2⟩
    refine ⟨lookup, ?_⟩
    intro row column
    constructor
    · -- lookup/base implies edge
      intro h
      rcases h with hbase | ⟨y, hy, hly⟩
      · exact hbase_edge row column hbase
      · by_contra hnotedge
        have hyf : y ∉ forbidden (tag row) := (hlookup_true _ _).mp hly
        apply hyf
        rw [hforbidden_mem]
        refine ⟨(row, column), ?_, rfl, hy⟩
        rw [hnonedge_edge]
        exact hnotedge
    · -- edge implies lookup/base
      intro hedge
      by_cases hbase : base row column
      · exact Or.inl hbase
      · apply Or.inr
        by_contra hno
        have hsub : available row column ⊆ forbidden (tag row) := by
          intro s hs
          by_contra h
          apply hno
          exact ⟨s, hs, (hlookup_true _ _).mpr h⟩
        have hblockerExists : ∀ s, s ∈ available row column →
            ∃ cell, cell ∈ nonedge ∧ tag cell.1 = tag row ∧ s ∈ available cell.1 cell.2 := by
          intro s hs
          have hsf : s ∈ forbidden (tag row) := hsub hs
          rw [hforbidden_mem] at hsf
          exact hsf
        let pickBlocker : Fin names → Fin rows × Fin cols := fun s =>
          if hs : s ∈ available row column then Classical.choose (hblockerExists s hs) else (row, column)
        have hpick : ∀ s, s ∈ available row column →
            pickBlocker s ∈ nonedge ∧ tag (pickBlocker s).1 = tag row ∧
              s ∈ available (pickBlocker s).1 (pickBlocker s).2 := by
          intro s hs
          simp only [pickBlocker]
          rw [dif_pos hs]
          exact Classical.choose_spec (hblockerExists s hs)
        let bad : Finset (Fin rows × Fin cols) := (available row column).image pickBlocker
        have hcard : bad.card ≤ (available row column).card := Finset.card_image_le
        have hbad_nonedge : ∀ cell ∈ bad, ¬ edge cell.1 cell.2 := by
          intro cell hcell
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hcell
          exact (hnonedge_edge _).mp ((hpick s hs).1)
        have hcover : ∀ symbol ∈ available row column,
            ∃ blocker ∈ bad, symbol ∈ available blocker.1 blocker.2 := by
          intro symbol hsymbol
          refine ⟨pickBlocker symbol, Finset.mem_image.mpr ⟨symbol, hsymbol, rfl⟩, (hpick symbol hsymbol).2.2⟩
        obtain ⟨separated, hsep, htag⟩ :=
          hRHS row column hedge hbase bad hcard hbad_nonedge hcover
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hsep
        exact htag (hpick s hs).2.1
