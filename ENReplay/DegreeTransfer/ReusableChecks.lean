module
public import EN.Certificate.ReplayDegreeMasks

@[expose] public section
namespace EN.Certificate.DegreeReuse

def zeros (n : Fin 6) : Array ℕ := Array.ofFn fun _ : Fin (n.val + 2) => (0 : ℕ)

theorem toLabel_leaves (n : Fin 6) (r : ReplayLabel) (h : r.leaves = zeros n) :
    (r.toLabel n).leaves = fun _ => 0 := by
  funext i
  simp [ReplayLabel.toLabel, h, zeros, getElem!_pos]

theorem relabel_leaves (n : Fin 6) (r : ReplayLabel) (σ : Equiv.Perm (Fin (n.val+2)))
    (h : r.leaves = zeros n) : (relabel (r.toLabel n) σ).leaves = fun _ => 0 := by
  unfold relabel
  dsimp only
  split <;> funext i <;> change (r.toLabel n).leaves (σ.symm i) = 0 <;>
    rw [toLabel_leaves n r h]


/-- For comparison of serialised keys, it suffices to orient the two pairs
and take the smaller and larger edge numbers. -/
private theorem oriented {a : ℕ} (x y : Fin a) :
    ((orient (x, y)).1 < (orient (x, y)).2 ↔ x ≠ y) ∧
    replayMarkNumber (orient (x,y)) = LabelledPattern.pairIndex x y := by
  unfold orient
  dsimp only
  split
  · rename_i h
    exact ⟨iff_of_true h h.ne, rfl⟩
  · rename_i h
    refine ⟨⟨fun h' => h'.ne', fun hn => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)⟩, ?_⟩
    exact pairIndex_comm _ _

def edgeTest {n : Fin 6} (t : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) (mask : ℕ) (ls : Array ℕ)
    (key : PatternKey) : Bool :=
  let a := σ t.firstMark.1
  let b := σ t.firstMark.2
  let c := σ t.secondMark.1
  let d := σ t.secondMark.2
  let u := LabelledPattern.pairIndex a b
  let v := LabelledPattern.pairIndex c d
  decide (a ≠ b ∧ c ≠ d ∧
    (⟨n.val + 2, mask, min u v, max u v, ls⟩ : PatternKey) = key)

private theorem edgeTest_eq {n : Fin 6} (t : LabelledPattern (n.val + 2))
    (σ : Equiv.Perm (Fin (n.val + 2))) (mask : ℕ) (ls : Array ℕ)
    (key : PatternKey) :
    edgeTest (n := n) t σ mask ls key =
      let u := relabel t σ
      decide (u.firstMark.1 < u.firstMark.2 ∧ u.secondMark.1 < u.secondMark.2 ∧
        replayMarkNumber u.firstMark ≤ replayMarkNumber u.secondMark ∧
        (⟨n.val + 2, mask, replayMarkNumber u.firstMark,
          replayMarkNumber u.secondMark, ls⟩ : PatternKey) = key) := by
  let p := orient (σ t.firstMark.1, σ t.firstMark.2)
  let q := orient (σ t.secondMark.1, σ t.secondMark.2)
  have hp := oriented (σ t.firstMark.1) (σ t.firstMark.2)
  have hq := oriented (σ t.secondMark.1) (σ t.secondMark.2)
  have hm : (Stability.relabelMarkedPattern t σ).firstMark = p := rfl
  rw [Bool.eq_iff_iff]
  simp only [edgeTest, relabel, hm, decide_eq_true_eq]
  rw [← hp.2, ← hq.2]
  split
  · rename_i hh
    have h : replayMarkNumber p ≤ replayMarkNumber q := hh
    rw [min_eq_left h, max_eq_right h]
    dsimp only
    exact (and_congr hp.1 (and_congr hq.1 (and_iff_right h))).symm
  · rename_i hh
    have h : replayMarkNumber q ≤ replayMarkNumber p := le_of_not_ge hh
    rw [min_eq_right h, max_eq_left h]
    dsimp only
    rw [and_left_comm]
    exact (and_congr hq.1 (and_congr hp.1 (and_iff_right h))).symm

/-- With zero leaves, permuting the leaf counts leaves the array unchanged. -/
def testMove (n : Fin 6) (raw : ReplayLabel) (key : PatternKey) (p : CheckedMaskMove) : Bool :=
  if n = p.level then
    let t := raw.toLabel p.level
    decide (t.mask = p.source) &&
      edgeTest (n := p.level) t (p.witness.checked p.level p.valid) p.destination.val raw.leaves key
  else false

theorem testMove_eq (n : Fin 6) (r : ReplayLabel) (key : PatternKey) (p : CheckedMaskMove)
    (h : r.leaves = zeros n) : testMove n r key p = maskMoveMatches n r key p := by
  by_cases hn : n = p.level
  · subst n
    simp only [testMove, maskMoveMatches, ↓reduceIte, edgeTest_eq, replayLabelFields, relabel_leaves _ _ _ h]
    rw [h]
    rfl
  · simp [testMove, maskMoveMatches, hn]

/-- Test the shortcut on each label. Nonzero labels use the original test. -/
def select : List (Fin 6 × ReplayLabel) → List (VerifiedReplayKey × CheckedMaskMove) →
    Option (List PatternKey)
  | [], [] => some []
  | (n, r) :: rs, (t, p) :: ws =>
    if (if r.leaves = zeros n then testMove n r t.key p else maskMoveMatches n r t.key p) then
      (select rs ws).map (t.key :: ·)
    else none
  | _, _ => none

theorem select_eq (rs : List (Fin 6 × ReplayLabel)) (ws : List (VerifiedReplayKey × CheckedMaskMove)) :
    select rs ws = replayMaskMoveKeys rs ws := by
  induction rs generalizing ws with
  | nil => cases ws <;> rfl
  | cons a rs ih =>
    obtain ⟨n,r⟩ := a
    cases ws with
    | nil => rfl
    | cons w ws =>
      obtain ⟨t,p⟩ := w
      by_cases h : r.leaves = zeros n
      · simp only [select, replayMaskMoveKeys, h, ↓reduceIte, ih, testMove_eq _ _ _ _ h]
      · simp only [select, replayMaskMoveKeys, h, ↓reduceIte, ih]
def checkMasks (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow) : Bool :=
  if K.val.1.val = data.level.val ∧ K.data.mask.val = data.mask.val ∧ i.val = data.vertex.val then
    (select (degreeInputsFromMasks K h i data.masks) witnesses).any fun keys =>
      decide (replayCollect replayPatternDescending ((serialize K, (1 : ℤ)) :: keys.map fun k => (k, -1)) =
        replayCollect replayPatternDescending row.terms.toList)
  else false


theorem checkMasks_sound (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (ws : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow) (hc : checkMasks K h i data ws row = true) :
    degreeRowCachedMasksOK K h i data ws row = true := by
  simpa only [checkMasks, degreeRowCachedMasksOK, select_eq] using hc
/-- In this case the integer coefficients occur in precisely the supplied order. -/
def checkOrdered (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow) : Bool :=
  if K.val.1.val = data.level.val ∧ K.data.mask.val = data.mask.val ∧ i.val = data.vertex.val then
    (select (degreeInputsFromMasks K h i data.masks) witnesses).any fun keys =>
      decide (((serialize K, (1 : ℤ)) :: keys.map fun k => (k, -1)) = row.terms.toList)
  else false

theorem ordered_sound (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (witnesses : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow) (hc : checkOrdered K h i data witnesses row = true) :
    degreeRowCachedMasksOK K h i data witnesses row = true := by
  unfold checkOrdered at hc
  rw [select_eq] at hc
  unfold degreeRowCachedMasksOK
  split at hc
  · rename_i hv
    rw [ite_eq_left hv]
    cases he : replayMaskMoveKeys (degreeInputsFromMasks K h i data.masks) witnesses with
    | none => simp [he] at hc
    | some keys =>
      simp only [he, Option.any_some, decide_eq_true_eq] at hc
      simp only [Option.any_some, decide_eq_true_eq]
      exact congrArg (replayCollect replayPatternDescending) hc
  · contradiction

/-- The closed equality directly compares the two lists, skipping the
    construction of a DecidableEq term for every individual key. -/
def certifiedTerms (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (ws : List (VerifiedReplayKey × CheckedMaskMove)) :
    Option (List (PatternKey × ℤ)) :=
  if K.val.1.val = data.level.val ∧ K.data.mask.val = data.mask.val ∧ i.val = data.vertex.val then
    (select (degreeInputsFromMasks K h i data.masks) ws).map fun keys =>
      (serialize K, (1 : ℤ)) :: keys.map fun k => (k, -1)
  else none

theorem exactTerms (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (ws : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow) (hc : certifiedTerms K h i data ws = some row.terms.toList) :
    degreeRowCachedMasksOK K h i data ws row = true := by
  apply ordered_sound
  unfold certifiedTerms at hc
  unfold checkOrdered
  split at hc
  · rename_i hv
    rw [ite_eq_left hv]
    cases he : select (degreeInputsFromMasks K h i data.masks) ws with
    | none => simp [he] at hc
    | some keys => simpa only [he, Option.map_some, Option.some.injEq, Option.any_some, decide_eq_true_eq] using hc
  · contradiction

theorem collectedTerms (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (data : CheckedDegreeMasks) (ws : List (VerifiedReplayKey × CheckedMaskMove))
    (row : WeightedRow)
    (hc : (certifiedTerms K h i data ws).map (replayCollect replayPatternDescending) =
      some (replayCollect replayPatternDescending row.terms.toList)) :
    degreeRowCachedMasksOK K h i data ws row = true := by
  apply checkMasks_sound
  unfold certifiedTerms at hc
  unfold checkMasks
  split at hc
  · rename_i hv
    rw [ite_eq_left hv]
    cases he : select (degreeInputsFromMasks K h i data.masks) ws with
    | none => simp [he] at hc
    | some keys => simpa only [he, Option.map_some, Option.some.injEq, Option.any_some, decide_eq_true_eq] using hc
  · contradiction
end EN.Certificate.DegreeReuse
