module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5198783) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00289, maskMove0), (EN.Certificate.SharedKeys.v00876, maskMove1), (EN.Certificate.SharedKeys.v01446, maskMove2), (EN.Certificate.SharedKeys.v01520, maskMove3), (EN.Certificate.SharedKeys.v02276, maskMove4), (EN.Certificate.SharedKeys.v02420, maskMove5), (EN.Certificate.SharedKeys.v02785, maskMove6), (EN.Certificate.SharedKeys.v02924, maskMove7), (EN.Certificate.SharedKeys.v03335, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-609309) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00279, maskMove0), (EN.Certificate.SharedKeys.v01107, maskMove9), (EN.Certificate.SharedKeys.v01446, maskMove2), (EN.Certificate.SharedKeys.v02028, maskMove10), (EN.Certificate.SharedKeys.v02276, maskMove4), (EN.Certificate.SharedKeys.v02552, maskMove11), (EN.Certificate.SharedKeys.v02785, maskMove6), (EN.Certificate.SharedKeys.v03089, maskMove12), (EN.Certificate.SharedKeys.v03335, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (300975) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00273, maskMove0), (EN.Certificate.SharedKeys.v01162, maskMove13), (EN.Certificate.SharedKeys.v01520, maskMove3), (EN.Certificate.SharedKeys.v02028, maskMove10), (EN.Certificate.SharedKeys.v02276, maskMove4), (EN.Certificate.SharedKeys.v02717, maskMove14), (EN.Certificate.SharedKeys.v02924, maskMove7), (EN.Certificate.SharedKeys.v03089, maskMove12), (EN.Certificate.SharedKeys.v03335, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-11313415) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00270, maskMove0), (EN.Certificate.SharedKeys.v01954, maskMove15), (EN.Certificate.SharedKeys.v02420, maskMove5), (EN.Certificate.SharedKeys.v02552, maskMove11), (EN.Certificate.SharedKeys.v02785, maskMove6), (EN.Certificate.SharedKeys.v02717, maskMove14), (EN.Certificate.SharedKeys.v02924, maskMove7), (EN.Certificate.SharedKeys.v03089, maskMove12), (EN.Certificate.SharedKeys.v03335, maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-11029667) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00106, maskMove16), (EN.Certificate.SharedKeys.v00317, maskMove0), (EN.Certificate.SharedKeys.v00560, maskMove17), (EN.Certificate.SharedKeys.v00560, maskMove18), (EN.Certificate.SharedKeys.v00706, maskMove19)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, maskMove20), (EN.Certificate.SharedKeys.v00373, maskMove21), (EN.Certificate.SharedKeys.v00560, maskMove17), (EN.Certificate.SharedKeys.v00638, maskMove22), (EN.Certificate.SharedKeys.v00706, maskMove19)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-775329) 16777216, #[(⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00317, maskMove0), (EN.Certificate.SharedKeys.v00892, maskMove1), (EN.Certificate.SharedKeys.v01462, maskMove2), (EN.Certificate.SharedKeys.v01462, maskMove3), (EN.Certificate.SharedKeys.v02292, maskMove4), (EN.Certificate.SharedKeys.v02449, maskMove5), (EN.Certificate.SharedKeys.v02840, maskMove6), (EN.Certificate.SharedKeys.v02840, maskMove23), (EN.Certificate.SharedKeys.v03356, maskMove8)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (3969027) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00308, maskMove24), (EN.Certificate.SharedKeys.v01120, maskMove9), (EN.Certificate.SharedKeys.v01462, maskMove2), (EN.Certificate.SharedKeys.v02049, maskMove10), (EN.Certificate.SharedKeys.v02292, maskMove4), (EN.Certificate.SharedKeys.v02586, maskMove11), (EN.Certificate.SharedKeys.v02840, maskMove6), (EN.Certificate.SharedKeys.v03110, maskMove12), (EN.Certificate.SharedKeys.v03356, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (3969027) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-39469015) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00305, maskMove0), (EN.Certificate.SharedKeys.v01975, maskMove15), (EN.Certificate.SharedKeys.v02449, maskMove5), (EN.Certificate.SharedKeys.v02586, maskMove11), (EN.Certificate.SharedKeys.v02840, maskMove6), (EN.Certificate.SharedKeys.v02586, maskMove14), (EN.Certificate.SharedKeys.v02840, maskMove23), (EN.Certificate.SharedKeys.v03110, maskMove12), (EN.Certificate.SharedKeys.v03356, maskMove8)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3841777) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00348, maskMove0), (EN.Certificate.SharedKeys.v00904, maskMove1), (EN.Certificate.SharedKeys.v01483, maskMove2), (EN.Certificate.SharedKeys.v01557, maskMove3), (EN.Certificate.SharedKeys.v02308, maskMove4), (EN.Certificate.SharedKeys.v02436, maskMove25), (EN.Certificate.SharedKeys.v02819, maskMove6), (EN.Certificate.SharedKeys.v02945, maskMove23), (EN.Certificate.SharedKeys.v03372, maskMove8)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2164981) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00338, maskMove0), (EN.Certificate.SharedKeys.v01141, maskMove9), (EN.Certificate.SharedKeys.v01483, maskMove2), (EN.Certificate.SharedKeys.v02065, maskMove10), (EN.Certificate.SharedKeys.v02308, maskMove4), (EN.Certificate.SharedKeys.v02565, maskMove11), (EN.Certificate.SharedKeys.v02819, maskMove6), (EN.Certificate.SharedKeys.v03126, maskMove12), (EN.Certificate.SharedKeys.v03372, maskMove8)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-4494273) 16777216, #[(⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00332, maskMove0), (EN.Certificate.SharedKeys.v01183, maskMove13), (EN.Certificate.SharedKeys.v01557, maskMove3), (EN.Certificate.SharedKeys.v02065, maskMove10), (EN.Certificate.SharedKeys.v02308, maskMove4), (EN.Certificate.SharedKeys.v02641, maskMove14), (EN.Certificate.SharedKeys.v02945, maskMove23), (EN.Certificate.SharedKeys.v03126, maskMove12), (EN.Certificate.SharedKeys.v03372, maskMove8)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-942541) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00329, maskMove0), (EN.Certificate.SharedKeys.v01864, maskMove15), (EN.Certificate.SharedKeys.v02436, maskMove25), (EN.Certificate.SharedKeys.v02565, maskMove11), (EN.Certificate.SharedKeys.v02819, maskMove6), (EN.Certificate.SharedKeys.v02641, maskMove14), (EN.Certificate.SharedKeys.v02945, maskMove23), (EN.Certificate.SharedKeys.v03126, maskMove12), (EN.Certificate.SharedKeys.v03372, maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2726735) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00093, maskMove16), (EN.Certificate.SharedKeys.v00383, maskMove26), (EN.Certificate.SharedKeys.v00550, maskMove18), (EN.Certificate.SharedKeys.v00644, maskMove22), (EN.Certificate.SharedKeys.v00697, maskMove19)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-11259031) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, maskMove0), (EN.Certificate.SharedKeys.v00308, maskMove1), (EN.Certificate.SharedKeys.v00544, maskMove2), (EN.Certificate.SharedKeys.v00550, maskMove3), (EN.Certificate.SharedKeys.v00697, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4269325) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00096, maskMove0), (EN.Certificate.SharedKeys.v00367, maskMove5), (EN.Certificate.SharedKeys.v00544, maskMove2), (EN.Certificate.SharedKeys.v00644, maskMove6), (EN.Certificate.SharedKeys.v00697, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6264005) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00383, maskMove1), (EN.Certificate.SharedKeys.v00925, maskMove7), (EN.Certificate.SharedKeys.v01499, maskMove8), (EN.Certificate.SharedKeys.v01578, maskMove9), (EN.Certificate.SharedKeys.v02324, maskMove10), (EN.Certificate.SharedKeys.v02461, maskMove11), (EN.Certificate.SharedKeys.v02882, maskMove12), (EN.Certificate.SharedKeys.v03000, maskMove13), (EN.Certificate.SharedKeys.v03443, maskMove14)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (253225) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00373, maskMove1), (EN.Certificate.SharedKeys.v01120, maskMove15), (EN.Certificate.SharedKeys.v01499, maskMove8), (EN.Certificate.SharedKeys.v02086, maskMove16), (EN.Certificate.SharedKeys.v02324, maskMove10), (EN.Certificate.SharedKeys.v02586, maskMove17), (EN.Certificate.SharedKeys.v02882, maskMove12), (EN.Certificate.SharedKeys.v03197, maskMove18), (EN.Certificate.SharedKeys.v03443, maskMove14)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-7656783) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00367, maskMove1), (EN.Certificate.SharedKeys.v01204, maskMove19), (EN.Certificate.SharedKeys.v01578, maskMove9), (EN.Certificate.SharedKeys.v02086, maskMove16), (EN.Certificate.SharedKeys.v02324, maskMove10), (EN.Certificate.SharedKeys.v02738, maskMove20), (EN.Certificate.SharedKeys.v03000, maskMove13), (EN.Certificate.SharedKeys.v03197, maskMove18), (EN.Certificate.SharedKeys.v03443, maskMove14)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-603485) 4194304, #[(⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00364, maskMove1), (EN.Certificate.SharedKeys.v01991, maskMove21), (EN.Certificate.SharedKeys.v02461, maskMove11), (EN.Certificate.SharedKeys.v02586, maskMove17), (EN.Certificate.SharedKeys.v02882, maskMove12), (EN.Certificate.SharedKeys.v02738, maskMove20), (EN.Certificate.SharedKeys.v03000, maskMove13), (EN.Certificate.SharedKeys.v03197, maskMove18), (EN.Certificate.SharedKeys.v03443, maskMove14)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-12041101) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00411, maskMove1), (EN.Certificate.SharedKeys.v00941, maskMove7), (EN.Certificate.SharedKeys.v01620, maskMove8), (EN.Certificate.SharedKeys.v01620, maskMove9), (EN.Certificate.SharedKeys.v02361, maskMove10), (EN.Certificate.SharedKeys.v02420, maskMove22), (EN.Certificate.SharedKeys.v02924, maskMove12), (EN.Certificate.SharedKeys.v02924, maskMove23), (EN.Certificate.SharedKeys.v03464, maskMove14)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (491539) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00402, maskMove24), (EN.Certificate.SharedKeys.v01238, maskMove25), (EN.Certificate.SharedKeys.v01620, maskMove8), (EN.Certificate.SharedKeys.v02149, maskMove16), (EN.Certificate.SharedKeys.v02361, maskMove10), (EN.Certificate.SharedKeys.v02620, maskMove26), (EN.Certificate.SharedKeys.v02924, maskMove12), (EN.Certificate.SharedKeys.v03218, maskMove18), (EN.Certificate.SharedKeys.v03464, maskMove14)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (491539) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1599183) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00399, maskMove1), (EN.Certificate.SharedKeys.v01832, maskMove21), (EN.Certificate.SharedKeys.v02420, maskMove22), (EN.Certificate.SharedKeys.v02620, maskMove26), (EN.Certificate.SharedKeys.v02924, maskMove12), (EN.Certificate.SharedKeys.v02620, maskMove20), (EN.Certificate.SharedKeys.v02924, maskMove23), (EN.Certificate.SharedKeys.v03218, maskMove18), (EN.Certificate.SharedKeys.v03464, maskMove14)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1847829) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00435, maskMove1), (EN.Certificate.SharedKeys.v00969, maskMove7), (EN.Certificate.SharedKeys.v01636, maskMove8), (EN.Certificate.SharedKeys.v01636, maskMove9), (EN.Certificate.SharedKeys.v02372, maskMove10), (EN.Certificate.SharedKeys.v02477, maskMove22), (EN.Certificate.SharedKeys.v02979, maskMove12), (EN.Certificate.SharedKeys.v02979, maskMove23), (EN.Certificate.SharedKeys.v03492, maskMove14)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1294491) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00426, maskMove24), (EN.Certificate.SharedKeys.v01217, maskMove15), (EN.Certificate.SharedKeys.v01636, maskMove8), (EN.Certificate.SharedKeys.v02165, maskMove16), (EN.Certificate.SharedKeys.v02372, maskMove10), (EN.Certificate.SharedKeys.v02675, maskMove26), (EN.Certificate.SharedKeys.v02979, maskMove12), (EN.Certificate.SharedKeys.v03246, maskMove18), (EN.Certificate.SharedKeys.v03492, maskMove14)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (1294491) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-878417) 8388608, #[(⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00423, maskMove1), (EN.Certificate.SharedKeys.v01885, maskMove21), (EN.Certificate.SharedKeys.v02477, maskMove22), (EN.Certificate.SharedKeys.v02675, maskMove26), (EN.Certificate.SharedKeys.v02979, maskMove12), (EN.Certificate.SharedKeys.v02675, maskMove20), (EN.Certificate.SharedKeys.v02979, maskMove23), (EN.Certificate.SharedKeys.v03246, maskMove18), (EN.Certificate.SharedKeys.v03492, maskMove14)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-827149) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00071, maskMove0), (EN.Certificate.SharedKeys.v00459, maskMove27), (EN.Certificate.SharedKeys.v00585, maskMove3), (EN.Certificate.SharedKeys.v00585, maskMove6), (EN.Certificate.SharedKeys.v00678, maskMove28)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, maskMove29), (EN.Certificate.SharedKeys.v00273, maskMove1), (EN.Certificate.SharedKeys.v00525, maskMove30), (EN.Certificate.SharedKeys.v00585, maskMove3), (EN.Certificate.SharedKeys.v00678, maskMove28)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 310
  destination := 62
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 822
  destination := 126
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, maskMove0), (EN.Certificate.SharedKeys.v00273, maskMove1), (EN.Certificate.SharedKeys.v00525, maskMove2), (EN.Certificate.SharedKeys.v00585, maskMove3), (EN.Certificate.SharedKeys.v00678, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-8958685) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00459, maskMove1), (EN.Certificate.SharedKeys.v00985, maskMove5), (EN.Certificate.SharedKeys.v01657, maskMove6), (EN.Certificate.SharedKeys.v01657, maskMove7), (EN.Certificate.SharedKeys.v02388, maskMove8), (EN.Certificate.SharedKeys.v02493, maskMove9), (EN.Certificate.SharedKeys.v03055, maskMove10), (EN.Certificate.SharedKeys.v03055, maskMove11), (EN.Certificate.SharedKeys.v03508, maskMove12)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-15237) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00450, maskMove13), (EN.Certificate.SharedKeys.v01162, maskMove14), (EN.Certificate.SharedKeys.v01657, maskMove6), (EN.Certificate.SharedKeys.v02202, maskMove15), (EN.Certificate.SharedKeys.v02388, maskMove8), (EN.Certificate.SharedKeys.v02717, maskMove16), (EN.Certificate.SharedKeys.v03055, maskMove10), (EN.Certificate.SharedKeys.v03262, maskMove17), (EN.Certificate.SharedKeys.v03508, maskMove12)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-15237) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-8891797) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00447, maskMove1), (EN.Certificate.SharedKeys.v02012, maskMove18), (EN.Certificate.SharedKeys.v02493, maskMove9), (EN.Certificate.SharedKeys.v02717, maskMove16), (EN.Certificate.SharedKeys.v03055, maskMove10), (EN.Certificate.SharedKeys.v02717, maskMove19), (EN.Certificate.SharedKeys.v03055, maskMove11), (EN.Certificate.SharedKeys.v03262, maskMove17), (EN.Certificate.SharedKeys.v03508, maskMove12)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-601237) 8388608, #[(⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00474, maskMove20), (EN.Certificate.SharedKeys.v01272, maskMove21), (EN.Certificate.SharedKeys.v01694, maskMove22), (EN.Certificate.SharedKeys.v02552, maskMove23), (EN.Certificate.SharedKeys.v03089, maskMove24), (EN.Certificate.SharedKeys.v02620, maskMove25), (EN.Certificate.SharedKeys.v03218, maskMove26), (EN.Certificate.SharedKeys.v03089, maskMove27), (EN.Certificate.SharedKeys.v03603, maskMove28)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5937593) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00471, maskMove20), (EN.Certificate.SharedKeys.v01409, maskMove29), (EN.Certificate.SharedKeys.v01694, maskMove22), (EN.Certificate.SharedKeys.v02620, maskMove30), (EN.Certificate.SharedKeys.v03089, maskMove24), (EN.Certificate.SharedKeys.v02772, maskMove31), (EN.Certificate.SharedKeys.v03218, maskMove26), (EN.Certificate.SharedKeys.v03218, maskMove32), (EN.Certificate.SharedKeys.v03603, maskMove28)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-601237) 8388608, #[(⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00474, maskMove20), (EN.Certificate.SharedKeys.v01272, maskMove21), (EN.Certificate.SharedKeys.v01694, maskMove22), (EN.Certificate.SharedKeys.v02552, maskMove23), (EN.Certificate.SharedKeys.v03089, maskMove24), (EN.Certificate.SharedKeys.v02620, maskMove25), (EN.Certificate.SharedKeys.v03218, maskMove26), (EN.Certificate.SharedKeys.v03089, maskMove27), (EN.Certificate.SharedKeys.v03603, maskMove28)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-29846570383116193385378121671954237) 168668518263967291245545341694509056, #[(⟨4, 30, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00471, maskMove20), (EN.Certificate.SharedKeys.v01409, maskMove29), (EN.Certificate.SharedKeys.v01694, maskMove22), (EN.Certificate.SharedKeys.v02620, maskMove30), (EN.Certificate.SharedKeys.v03089, maskMove24), (EN.Certificate.SharedKeys.v02772, maskMove31), (EN.Certificate.SharedKeys.v03218, maskMove26), (EN.Certificate.SharedKeys.v03218, maskMove32), (EN.Certificate.SharedKeys.v03603, maskMove28)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (14312002697078805808173816645367029) 1539597148193990998540987950618902528, #[(⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00502, maskMove33), (EN.Certificate.SharedKeys.v01293, maskMove21), (EN.Certificate.SharedKeys.v01710, maskMove22), (EN.Certificate.SharedKeys.v02565, maskMove23), (EN.Certificate.SharedKeys.v03126, maskMove24), (EN.Certificate.SharedKeys.v02565, maskMove25), (EN.Certificate.SharedKeys.v03126, maskMove26), (EN.Certificate.SharedKeys.v03147, maskMove27), (EN.Certificate.SharedKeys.v03616, maskMove28)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1850749954653355515547404841051461931) 6928187166872959493434445777785061376, #[(⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00495, maskMove33), (EN.Certificate.SharedKeys.v01430, maskMove29), (EN.Certificate.SharedKeys.v01710, maskMove22), (EN.Certificate.SharedKeys.v02696, maskMove30), (EN.Certificate.SharedKeys.v03126, maskMove24), (EN.Certificate.SharedKeys.v02696, maskMove34), (EN.Certificate.SharedKeys.v03126, maskMove26), (EN.Certificate.SharedKeys.v03234, maskMove32), (EN.Certificate.SharedKeys.v03616, maskMove28)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-9943645) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00490, maskMove35), (EN.Certificate.SharedKeys.v01330, maskMove36), (EN.Certificate.SharedKeys.v02565, maskMove23), (EN.Certificate.SharedKeys.v02696, maskMove30), (EN.Certificate.SharedKeys.v03126, maskMove24), (EN.Certificate.SharedKeys.v01726, maskMove37), (EN.Certificate.SharedKeys.v03147, maskMove27), (EN.Certificate.SharedKeys.v03234, maskMove32), (EN.Certificate.SharedKeys.v03616, maskMove28)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1026562156617136102306006610780301025) 6928187166872959493434445777785061376, #[(⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (62473565883433202718278590266207) 567907468902246771870523036008448, #[(⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00514, maskMove38), (EN.Certificate.SharedKeys.v01351, maskMove21), (EN.Certificate.SharedKeys.v01738, maskMove22), (EN.Certificate.SharedKeys.v02607, maskMove23), (EN.Certificate.SharedKeys.v03176, maskMove24), (EN.Certificate.SharedKeys.v02662, maskMove25), (EN.Certificate.SharedKeys.v03176, maskMove39), (EN.Certificate.SharedKeys.v03176, maskMove27), (EN.Certificate.SharedKeys.v03632, maskMove28)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (3691209) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00514, maskMove38), (EN.Certificate.SharedKeys.v01351, maskMove21), (EN.Certificate.SharedKeys.v01738, maskMove22), (EN.Certificate.SharedKeys.v02607, maskMove23), (EN.Certificate.SharedKeys.v03176, maskMove24), (EN.Certificate.SharedKeys.v02662, maskMove25), (EN.Certificate.SharedKeys.v03176, maskMove39), (EN.Certificate.SharedKeys.v03176, maskMove27), (EN.Certificate.SharedKeys.v03632, maskMove28)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (3691209) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00514, maskMove38), (EN.Certificate.SharedKeys.v01351, maskMove21), (EN.Certificate.SharedKeys.v01738, maskMove22), (EN.Certificate.SharedKeys.v02607, maskMove23), (EN.Certificate.SharedKeys.v03176, maskMove24), (EN.Certificate.SharedKeys.v02662, maskMove25), (EN.Certificate.SharedKeys.v03176, maskMove39), (EN.Certificate.SharedKeys.v03176, maskMove27), (EN.Certificate.SharedKeys.v03632, maskMove28)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (3691209) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00514, maskMove0), (EN.Certificate.SharedKeys.v01351, maskMove1), (EN.Certificate.SharedKeys.v01738, maskMove2), (EN.Certificate.SharedKeys.v02607, maskMove3), (EN.Certificate.SharedKeys.v03176, maskMove4), (EN.Certificate.SharedKeys.v02662, maskMove5), (EN.Certificate.SharedKeys.v03176, maskMove6), (EN.Certificate.SharedKeys.v03176, maskMove7), (EN.Certificate.SharedKeys.v03632, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-167153) 2097152, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00530, maskMove9), (EN.Certificate.SharedKeys.v01446, maskMove10), (EN.Certificate.SharedKeys.v01751, maskMove11), (EN.Certificate.SharedKeys.v02785, maskMove12), (EN.Certificate.SharedKeys.v03274, maskMove13), (EN.Certificate.SharedKeys.v02785, maskMove14), (EN.Certificate.SharedKeys.v03274, maskMove15), (EN.Certificate.SharedKeys.v03520, maskMove16), (EN.Certificate.SharedKeys.v03641, maskMove17)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-167153) 2097152, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3505913) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00525, maskMove18), (EN.Certificate.SharedKeys.v02202, maskMove19), (EN.Certificate.SharedKeys.v02785, maskMove12), (EN.Certificate.SharedKeys.v02785, maskMove20), (EN.Certificate.SharedKeys.v03274, maskMove13), (EN.Certificate.SharedKeys.v03262, maskMove21), (EN.Certificate.SharedKeys.v03520, maskMove16), (EN.Certificate.SharedKeys.v03520, maskMove22), (EN.Certificate.SharedKeys.v03641, maskMove17)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3505913) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3316581) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00560, maskMove23), (EN.Certificate.SharedKeys.v01462, maskMove10), (EN.Certificate.SharedKeys.v01759, maskMove11), (EN.Certificate.SharedKeys.v02806, maskMove12), (EN.Certificate.SharedKeys.v03286, maskMove13), (EN.Certificate.SharedKeys.v02840, maskMove14), (EN.Certificate.SharedKeys.v03307, maskMove15), (EN.Certificate.SharedKeys.v03548, maskMove24), (EN.Certificate.SharedKeys.v03665, maskMove17)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-771153) 8388608, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00550, maskMove23), (EN.Certificate.SharedKeys.v01499, maskMove25), (EN.Certificate.SharedKeys.v01759, maskMove11), (EN.Certificate.SharedKeys.v02861, maskMove20), (EN.Certificate.SharedKeys.v03286, maskMove13), (EN.Certificate.SharedKeys.v02882, maskMove26), (EN.Certificate.SharedKeys.v03307, maskMove15), (EN.Certificate.SharedKeys.v03561, maskMove22), (EN.Certificate.SharedKeys.v03665, maskMove17)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-5146969) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00544, maskMove23), (EN.Certificate.SharedKeys.v02086, maskMove19), (EN.Certificate.SharedKeys.v02806, maskMove12), (EN.Certificate.SharedKeys.v02861, maskMove20), (EN.Certificate.SharedKeys.v03286, maskMove13), (EN.Certificate.SharedKeys.v03197, maskMove21), (EN.Certificate.SharedKeys.v03548, maskMove24), (EN.Certificate.SharedKeys.v03561, maskMove22), (EN.Certificate.SharedKeys.v03665, maskMove17)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2748621) 8388608, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00541, maskMove23), (EN.Certificate.SharedKeys.v02218, maskMove27), (EN.Certificate.SharedKeys.v02840, maskMove14), (EN.Certificate.SharedKeys.v02882, maskMove26), (EN.Certificate.SharedKeys.v03307, maskMove15), (EN.Certificate.SharedKeys.v03197, maskMove21), (EN.Certificate.SharedKeys.v03548, maskMove24), (EN.Certificate.SharedKeys.v03561, maskMove22), (EN.Certificate.SharedKeys.v03665, maskMove17)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (9279) 2097152, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00595, maskMove23), (EN.Certificate.SharedKeys.v01520, maskMove10), (EN.Certificate.SharedKeys.v01775, maskMove11), (EN.Certificate.SharedKeys.v02785, maskMove28), (EN.Certificate.SharedKeys.v03335, maskMove13), (EN.Certificate.SharedKeys.v02924, maskMove29), (EN.Certificate.SharedKeys.v03464, maskMove15), (EN.Certificate.SharedKeys.v03520, maskMove24), (EN.Certificate.SharedKeys.v03702, maskMove17)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4133929) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00585, maskMove23), (EN.Certificate.SharedKeys.v01657, maskMove25), (EN.Certificate.SharedKeys.v01775, maskMove11), (EN.Certificate.SharedKeys.v03021, maskMove20), (EN.Certificate.SharedKeys.v03335, maskMove13), (EN.Certificate.SharedKeys.v03055, maskMove26), (EN.Certificate.SharedKeys.v03464, maskMove15), (EN.Certificate.SharedKeys.v03603, maskMove30), (EN.Certificate.SharedKeys.v03702, maskMove17)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (18845) 4194304, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00579, maskMove23), (EN.Certificate.SharedKeys.v02028, maskMove19), (EN.Certificate.SharedKeys.v02785, maskMove28), (EN.Certificate.SharedKeys.v03021, maskMove20), (EN.Certificate.SharedKeys.v03335, maskMove13), (EN.Certificate.SharedKeys.v03089, maskMove21), (EN.Certificate.SharedKeys.v03520, maskMove24), (EN.Certificate.SharedKeys.v03603, maskMove30), (EN.Certificate.SharedKeys.v03702, maskMove17)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-5749573) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00576, maskMove23), (EN.Certificate.SharedKeys.v02239, maskMove27), (EN.Certificate.SharedKeys.v02924, maskMove29), (EN.Certificate.SharedKeys.v03055, maskMove26), (EN.Certificate.SharedKeys.v03464, maskMove15), (EN.Certificate.SharedKeys.v03089, maskMove21), (EN.Certificate.SharedKeys.v03520, maskMove24), (EN.Certificate.SharedKeys.v03603, maskMove30), (EN.Certificate.SharedKeys.v03702, maskMove17)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3061365) 33554432, #[(⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00623, maskMove23), (EN.Certificate.SharedKeys.v01541, maskMove10), (EN.Certificate.SharedKeys.v01791, maskMove11), (EN.Certificate.SharedKeys.v02819, maskMove28), (EN.Certificate.SharedKeys.v03372, maskMove13), (EN.Certificate.SharedKeys.v02819, maskMove29), (EN.Certificate.SharedKeys.v03372, maskMove15), (EN.Certificate.SharedKeys.v03536, maskMove24), (EN.Certificate.SharedKeys.v03718, maskMove17)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-20924497) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00616, maskMove23), (EN.Certificate.SharedKeys.v01678, maskMove25), (EN.Certificate.SharedKeys.v01791, maskMove11), (EN.Certificate.SharedKeys.v03034, maskMove20), (EN.Certificate.SharedKeys.v03372, maskMove13), (EN.Certificate.SharedKeys.v03034, maskMove26), (EN.Certificate.SharedKeys.v03372, maskMove15), (EN.Certificate.SharedKeys.v03616, maskMove22), (EN.Certificate.SharedKeys.v03718, maskMove17)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-6487431) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00611, maskMove18), (EN.Certificate.SharedKeys.v02107, maskMove19), (EN.Certificate.SharedKeys.v02819, maskMove28), (EN.Certificate.SharedKeys.v03034, maskMove20), (EN.Certificate.SharedKeys.v03372, maskMove13), (EN.Certificate.SharedKeys.v03147, maskMove21), (EN.Certificate.SharedKeys.v03536, maskMove24), (EN.Certificate.SharedKeys.v03616, maskMove22), (EN.Certificate.SharedKeys.v03718, maskMove17)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00112
end
