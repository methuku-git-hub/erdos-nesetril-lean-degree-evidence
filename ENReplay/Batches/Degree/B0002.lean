module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P003
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-6487431) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00611, maskMove0), (EN.Certificate.SharedKeys.v02107, maskMove1), (EN.Certificate.SharedKeys.v02819, maskMove2), (EN.Certificate.SharedKeys.v03034, maskMove3), (EN.Certificate.SharedKeys.v03372, maskMove4), (EN.Certificate.SharedKeys.v03147, maskMove5), (EN.Certificate.SharedKeys.v03536, maskMove6), (EN.Certificate.SharedKeys.v03616, maskMove7), (EN.Certificate.SharedKeys.v03718, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-5500077) 33554432, #[(⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00644, maskMove9), (EN.Certificate.SharedKeys.v01578, maskMove10), (EN.Certificate.SharedKeys.v01807, maskMove11), (EN.Certificate.SharedKeys.v02861, maskMove2), (EN.Certificate.SharedKeys.v03393, maskMove4), (EN.Certificate.SharedKeys.v03000, maskMove12), (EN.Certificate.SharedKeys.v03480, maskMove13), (EN.Certificate.SharedKeys.v03561, maskMove6), (EN.Certificate.SharedKeys.v03730, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5500077) 33554432, #[(⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5293661) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00638, maskMove14), (EN.Certificate.SharedKeys.v02049, maskMove1), (EN.Certificate.SharedKeys.v02861, maskMove2), (EN.Certificate.SharedKeys.v02861, maskMove15), (EN.Certificate.SharedKeys.v03393, maskMove4), (EN.Certificate.SharedKeys.v03110, maskMove5), (EN.Certificate.SharedKeys.v03561, maskMove6), (EN.Certificate.SharedKeys.v03561, maskMove16), (EN.Certificate.SharedKeys.v03730, maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-16530187) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00635, maskMove14), (EN.Certificate.SharedKeys.v02260, maskMove17), (EN.Certificate.SharedKeys.v03000, maskMove12), (EN.Certificate.SharedKeys.v03000, maskMove18), (EN.Certificate.SharedKeys.v03480, maskMove13), (EN.Certificate.SharedKeys.v03110, maskMove5), (EN.Certificate.SharedKeys.v03561, maskMove6), (EN.Certificate.SharedKeys.v03561, maskMove16), (EN.Certificate.SharedKeys.v03730, maskMove8)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-245673) 8388608, #[(⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00664, maskMove19), (EN.Certificate.SharedKeys.v01599, maskMove10), (EN.Certificate.SharedKeys.v01819, maskMove11), (EN.Certificate.SharedKeys.v02903, maskMove2), (EN.Certificate.SharedKeys.v03422, maskMove4), (EN.Certificate.SharedKeys.v02958, maskMove12), (EN.Certificate.SharedKeys.v03422, maskMove20), (EN.Certificate.SharedKeys.v03582, maskMove6), (EN.Certificate.SharedKeys.v03746, maskMove8)]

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
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-245673) 8388608, #[(⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00664, maskMove19), (EN.Certificate.SharedKeys.v01599, maskMove10), (EN.Certificate.SharedKeys.v01819, maskMove11), (EN.Certificate.SharedKeys.v02903, maskMove2), (EN.Certificate.SharedKeys.v03422, maskMove4), (EN.Certificate.SharedKeys.v02958, maskMove12), (EN.Certificate.SharedKeys.v03422, maskMove20), (EN.Certificate.SharedKeys.v03582, maskMove6), (EN.Certificate.SharedKeys.v03746, maskMove8)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1587717) 16777216, #[(⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00659, maskMove19), (EN.Certificate.SharedKeys.v02128, maskMove1), (EN.Certificate.SharedKeys.v02903, maskMove2), (EN.Certificate.SharedKeys.v02958, maskMove15), (EN.Certificate.SharedKeys.v03422, maskMove4), (EN.Certificate.SharedKeys.v03163, maskMove5), (EN.Certificate.SharedKeys.v03582, maskMove6), (EN.Certificate.SharedKeys.v03582, maskMove21), (EN.Certificate.SharedKeys.v03746, maskMove8)]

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
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1587717) 16777216, #[(⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00659, maskMove19), (EN.Certificate.SharedKeys.v02128, maskMove1), (EN.Certificate.SharedKeys.v02903, maskMove2), (EN.Certificate.SharedKeys.v02958, maskMove15), (EN.Certificate.SharedKeys.v03422, maskMove4), (EN.Certificate.SharedKeys.v03163, maskMove5), (EN.Certificate.SharedKeys.v03582, maskMove6), (EN.Certificate.SharedKeys.v03582, maskMove21), (EN.Certificate.SharedKeys.v03746, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2907235) 33554432, #[(⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00683, maskMove22), (EN.Certificate.SharedKeys.v02276, maskMove23), (EN.Certificate.SharedKeys.v03274, maskMove24), (EN.Certificate.SharedKeys.v03335, maskMove25), (EN.Certificate.SharedKeys.v03641, maskMove26), (EN.Certificate.SharedKeys.v03335, maskMove27), (EN.Certificate.SharedKeys.v03641, maskMove28), (EN.Certificate.SharedKeys.v03702, maskMove29), (EN.Certificate.SharedKeys.v03759, maskMove30)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2907235) 33554432, #[(⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4263271) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00678, maskMove31), (EN.Certificate.SharedKeys.v02388, maskMove32), (EN.Certificate.SharedKeys.v03335, maskMove25), (EN.Certificate.SharedKeys.v03335, maskMove33), (EN.Certificate.SharedKeys.v03641, maskMove26), (EN.Certificate.SharedKeys.v03508, maskMove34), (EN.Certificate.SharedKeys.v03702, maskMove29), (EN.Certificate.SharedKeys.v03702, maskMove35), (EN.Certificate.SharedKeys.v03759, maskMove30)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-4263271) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-5298373) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00706, maskMove36), (EN.Certificate.SharedKeys.v02292, maskMove23), (EN.Certificate.SharedKeys.v03286, maskMove24), (EN.Certificate.SharedKeys.v03286, maskMove25), (EN.Certificate.SharedKeys.v03653, maskMove26), (EN.Certificate.SharedKeys.v03356, maskMove27), (EN.Certificate.SharedKeys.v03665, maskMove28), (EN.Certificate.SharedKeys.v03665, maskMove29), (EN.Certificate.SharedKeys.v03767, maskMove30)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2952821) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00697, maskMove37), (EN.Certificate.SharedKeys.v02324, maskMove38), (EN.Certificate.SharedKeys.v03286, maskMove24), (EN.Certificate.SharedKeys.v03393, maskMove33), (EN.Certificate.SharedKeys.v03653, maskMove26), (EN.Certificate.SharedKeys.v03443, maskMove39), (EN.Certificate.SharedKeys.v03665, maskMove28), (EN.Certificate.SharedKeys.v03730, maskMove35), (EN.Certificate.SharedKeys.v03767, maskMove30)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2952821) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows00128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 287
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 2079
  destination := 63
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2335
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8479
  destination := 127
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 10271
  destination := 127
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10527
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 16671
  destination := 127
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 18463
  destination := 127
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 18719
  destination := 255
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 24607
  destination := 127
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24863
  destination := 255
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 26655
  destination := 255
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26911
  destination := 511
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 271
  destination := 61
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 2319
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 8463
  destination := 126
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 10511
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 16655
  destination := 126
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 18703
  destination := 254
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24847
  destination := 254
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26895
  destination := 510
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-14787425) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00694, maskMove0), (EN.Certificate.SharedKeys.v02404, maskMove1), (EN.Certificate.SharedKeys.v03356, maskMove2), (EN.Certificate.SharedKeys.v03443, maskMove3), (EN.Certificate.SharedKeys.v03665, maskMove4), (EN.Certificate.SharedKeys.v03443, maskMove5), (EN.Certificate.SharedKeys.v03665, maskMove6), (EN.Certificate.SharedKeys.v03730, maskMove7), (EN.Certificate.SharedKeys.v03767, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3520087) 67108864, #[(⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00718, maskMove9), (EN.Certificate.SharedKeys.v02345, maskMove10), (EN.Certificate.SharedKeys.v03323, maskMove11), (EN.Certificate.SharedKeys.v03409, maskMove12), (EN.Certificate.SharedKeys.v03686, maskMove13), (EN.Certificate.SharedKeys.v03409, maskMove2), (EN.Certificate.SharedKeys.v03686, maskMove4), (EN.Certificate.SharedKeys.v03686, maskMove14), (EN.Certificate.SharedKeys.v03779, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3520087) 67108864, #[(⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3520087) 67108864, #[(⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00718, maskMove9), (EN.Certificate.SharedKeys.v02345, maskMove10), (EN.Certificate.SharedKeys.v03323, maskMove11), (EN.Certificate.SharedKeys.v03409, maskMove12), (EN.Certificate.SharedKeys.v03686, maskMove13), (EN.Certificate.SharedKeys.v03409, maskMove2), (EN.Certificate.SharedKeys.v03686, maskMove4), (EN.Certificate.SharedKeys.v03686, maskMove14), (EN.Certificate.SharedKeys.v03779, maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3520087) 67108864, #[(⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 3]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-929281) 16777216, #[(⟨2, 1, 0, 0, #[0, 3]⟩, 1), (⟨2, 1, 0, 0, #[0, 4]⟩, -1), (⟨3, 3, 0, 0, #[3, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00004, maskMove15), (EN.Certificate.SharedKeys.v00043, maskMove16), (EN.Certificate.SharedKeys.v00081, maskMove17)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 3]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (2943215) 67108864, #[(⟨2, 1, 0, 0, #[0, 3]⟩, 1), (⟨2, 1, 0, 0, #[1, 3]⟩, -1), (⟨3, 3, 0, 0, #[0, 3, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00008, maskMove15), (EN.Certificate.SharedKeys.v00024, maskMove18), (EN.Certificate.SharedKeys.v00081, maskMove17)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4200507) 67108864, #[(⟨3, 3, 0, 0, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00043, maskMove18), (EN.Certificate.SharedKeys.v00133, maskMove19), (EN.Certificate.SharedKeys.v00299, maskMove20), (EN.Certificate.SharedKeys.v00418, maskMove21), (EN.Certificate.SharedKeys.v00605, maskMove22)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-8323059) 67108864, #[(⟨3, 3, 0, 0, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00040, maskMove18), (EN.Certificate.SharedKeys.v00173, maskMove23), (EN.Certificate.SharedKeys.v00299, maskMove20), (EN.Certificate.SharedKeys.v00477, maskMove24), (EN.Certificate.SharedKeys.v00605, maskMove22)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-193279) 1048576, #[(⟨3, 3, 0, 0, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00038, maskMove18), (EN.Certificate.SharedKeys.v00245, maskMove25), (EN.Certificate.SharedKeys.v00418, maskMove21), (EN.Certificate.SharedKeys.v00477, maskMove24), (EN.Certificate.SharedKeys.v00605, maskMove22)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (48493) 8388608, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00133, maskMove19), (EN.Certificate.SharedKeys.v00733, maskMove26), (EN.Certificate.SharedKeys.v00887, maskMove27), (EN.Certificate.SharedKeys.v00952, maskMove28), (EN.Certificate.SharedKeys.v01535, maskMove29), (EN.Certificate.SharedKeys.v00952, maskMove30), (EN.Certificate.SharedKeys.v01535, maskMove31), (EN.Certificate.SharedKeys.v01631, maskMove32), (EN.Certificate.SharedKeys.v01786, maskMove33)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (828835) 67108864, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00130, maskMove19), (EN.Certificate.SharedKeys.v00760, maskMove34), (EN.Certificate.SharedKeys.v00887, maskMove27), (EN.Certificate.SharedKeys.v01287, maskMove35), (EN.Certificate.SharedKeys.v01535, maskMove29), (EN.Certificate.SharedKeys.v01287, maskMove36), (EN.Certificate.SharedKeys.v01535, maskMove31), (EN.Certificate.SharedKeys.v01705, maskMove37), (EN.Certificate.SharedKeys.v01786, maskMove33)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-187213) 33554432, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00127, maskMove38), (EN.Certificate.SharedKeys.v00817, maskMove39), (EN.Certificate.SharedKeys.v00952, maskMove28), (EN.Certificate.SharedKeys.v01287, maskMove35), (EN.Certificate.SharedKeys.v01535, maskMove29), (EN.Certificate.SharedKeys.v01383, maskMove40), (EN.Certificate.SharedKeys.v01631, maskMove32), (EN.Certificate.SharedKeys.v01705, maskMove37), (EN.Certificate.SharedKeys.v01786, maskMove33)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-187213) 33554432, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5492112073886189771537601931076885105) 48576533260022579878717058408018608128, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00733, maskMove26), (EN.Certificate.SharedKeys.v03787, maskMove41), (EN.Certificate.SharedKeys.v03834, maskMove42), (EN.Certificate.SharedKeys.v03854, maskMove43), (EN.Certificate.SharedKeys.v04150, maskMove44), (EN.Certificate.SharedKeys.v03854, maskMove45), (EN.Certificate.SharedKeys.v04150, maskMove46), (EN.Certificate.SharedKeys.v04180, maskMove47), (EN.Certificate.SharedKeys.v04394, maskMove48), (EN.Certificate.SharedKeys.v03854, maskMove49), (EN.Certificate.SharedKeys.v04150, maskMove50), (EN.Certificate.SharedKeys.v04180, maskMove51), (EN.Certificate.SharedKeys.v04394, maskMove52), (EN.Certificate.SharedKeys.v04180, maskMove53), (EN.Certificate.SharedKeys.v04394, maskMove54), (EN.Certificate.SharedKeys.v04425, maskMove55), (EN.Certificate.SharedKeys.v04474, maskMove56)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-6439165317007692419114628761536099) 144573015654829106781896007166722048, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00730, maskMove26), (EN.Certificate.SharedKeys.v03795, maskMove57), (EN.Certificate.SharedKeys.v03834, maskMove42), (EN.Certificate.SharedKeys.v04068, maskMove58), (EN.Certificate.SharedKeys.v04150, maskMove44), (EN.Certificate.SharedKeys.v04068, maskMove59), (EN.Certificate.SharedKeys.v04150, maskMove46), (EN.Certificate.SharedKeys.v04318, maskMove60), (EN.Certificate.SharedKeys.v04394, maskMove48), (EN.Certificate.SharedKeys.v04068, maskMove61), (EN.Certificate.SharedKeys.v04150, maskMove50), (EN.Certificate.SharedKeys.v04318, maskMove62), (EN.Certificate.SharedKeys.v04394, maskMove52), (EN.Certificate.SharedKeys.v04318, maskMove63), (EN.Certificate.SharedKeys.v04394, maskMove54), (EN.Certificate.SharedKeys.v04448, maskMove64), (EN.Certificate.SharedKeys.v04474, maskMove56)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2063
  destination := 61
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2079
  destination := 63
  witness := ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2319
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2335
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10255
  destination := 126
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10271
  destination := 127
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10511
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10527
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 18447
  destination := 126
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 18463
  destination := 127
  witness := ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18703
  destination := 254
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18719
  destination := 255
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26639
  destination := 254
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26655
  destination := 255
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26895
  destination := 510
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 26911
  destination := 511
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 287
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8223
  destination := 63
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8479
  destination := 127
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 16415
  destination := 63
  witness := ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 16671
  destination := 127
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 24607
  destination := 127
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24863
  destination := 255
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 271
  destination := 61
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8463
  destination := 126
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16655
  destination := 126
  witness := ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 24847
  destination := 254
  witness := ⟨#[0, 2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8207
  destination := 61
  witness := ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24591
  destination := 126
  witness := ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-289201943076432373691927952203237935) 48576533260022579878717058408018608128, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00727, maskMove0), (EN.Certificate.SharedKeys.v03811, maskMove1), (EN.Certificate.SharedKeys.v03854, maskMove2), (EN.Certificate.SharedKeys.v04068, maskMove3), (EN.Certificate.SharedKeys.v04150, maskMove4), (EN.Certificate.SharedKeys.v04098, maskMove5), (EN.Certificate.SharedKeys.v04180, maskMove6), (EN.Certificate.SharedKeys.v04318, maskMove7), (EN.Certificate.SharedKeys.v04394, maskMove8), (EN.Certificate.SharedKeys.v04098, maskMove9), (EN.Certificate.SharedKeys.v04180, maskMove10), (EN.Certificate.SharedKeys.v04318, maskMove11), (EN.Certificate.SharedKeys.v04394, maskMove12), (EN.Certificate.SharedKeys.v04349, maskMove13), (EN.Certificate.SharedKeys.v04425, maskMove14), (EN.Certificate.SharedKeys.v04448, maskMove15), (EN.Certificate.SharedKeys.v04474, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-199767) 33554432, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-199767) 33554432, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-10212685) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00066, maskMove17), (EN.Certificate.SharedKeys.v00157, maskMove18), (EN.Certificate.SharedKeys.v00358, maskMove19), (EN.Certificate.SharedKeys.v00358, maskMove20), (EN.Certificate.SharedKeys.v00630, maskMove21)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-8849053) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00063, maskMove22), (EN.Certificate.SharedKeys.v00210, maskMove23), (EN.Certificate.SharedKeys.v00358, maskMove19), (EN.Certificate.SharedKeys.v00509, maskMove24), (EN.Certificate.SharedKeys.v00630, maskMove21)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-8849053) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (4337909) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00157, maskMove18), (EN.Certificate.SharedKeys.v00745, maskMove25), (EN.Certificate.SharedKeys.v00919, maskMove26), (EN.Certificate.SharedKeys.v00919, maskMove27), (EN.Certificate.SharedKeys.v01552, maskMove28), (EN.Certificate.SharedKeys.v00965, maskMove29), (EN.Certificate.SharedKeys.v01572, maskMove30), (EN.Certificate.SharedKeys.v01572, maskMove31), (EN.Certificate.SharedKeys.v01802, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (4713005) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00153, maskMove33), (EN.Certificate.SharedKeys.v00780, maskMove34), (EN.Certificate.SharedKeys.v00919, maskMove26), (EN.Certificate.SharedKeys.v01304, maskMove35), (EN.Certificate.SharedKeys.v01552, maskMove28), (EN.Certificate.SharedKeys.v01324, maskMove36), (EN.Certificate.SharedKeys.v01572, maskMove30), (EN.Certificate.SharedKeys.v01721, maskMove37), (EN.Certificate.SharedKeys.v01802, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (4713005) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1621405) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00151, maskMove18), (EN.Certificate.SharedKeys.v00834, maskMove38), (EN.Certificate.SharedKeys.v00965, maskMove29), (EN.Certificate.SharedKeys.v01324, maskMove36), (EN.Certificate.SharedKeys.v01572, maskMove30), (EN.Certificate.SharedKeys.v01324, maskMove39), (EN.Certificate.SharedKeys.v01572, maskMove31), (EN.Certificate.SharedKeys.v01721, maskMove37), (EN.Certificate.SharedKeys.v01802, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5548018347023495365355994008750372447) 13856374333745918986868891555570122752, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00745, maskMove25), (EN.Certificate.SharedKeys.v03791, maskMove40), (EN.Certificate.SharedKeys.v03843, maskMove41), (EN.Certificate.SharedKeys.v03843, maskMove2), (EN.Certificate.SharedKeys.v04156, maskMove4), (EN.Certificate.SharedKeys.v03859, maskMove42), (EN.Certificate.SharedKeys.v04161, maskMove43), (EN.Certificate.SharedKeys.v04161, maskMove6), (EN.Certificate.SharedKeys.v04400, maskMove8), (EN.Certificate.SharedKeys.v03859, maskMove44), (EN.Certificate.SharedKeys.v04161, maskMove45), (EN.Certificate.SharedKeys.v04161, maskMove10), (EN.Certificate.SharedKeys.v04400, maskMove12), (EN.Certificate.SharedKeys.v04186, maskMove46), (EN.Certificate.SharedKeys.v04406, maskMove47), (EN.Certificate.SharedKeys.v04406, maskMove14), (EN.Certificate.SharedKeys.v04479, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (791394325817281970488770973126652743) 4618791444581972995622963851856707584, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00741, maskMove48), (EN.Certificate.SharedKeys.v03800, maskMove49), (EN.Certificate.SharedKeys.v03843, maskMove41), (EN.Certificate.SharedKeys.v04074, maskMove3), (EN.Certificate.SharedKeys.v04156, maskMove4), (EN.Certificate.SharedKeys.v04079, maskMove50), (EN.Certificate.SharedKeys.v04161, maskMove43), (EN.Certificate.SharedKeys.v04324, maskMove7), (EN.Certificate.SharedKeys.v04400, maskMove8), (EN.Certificate.SharedKeys.v04079, maskMove51), (EN.Certificate.SharedKeys.v04161, maskMove45), (EN.Certificate.SharedKeys.v04324, maskMove11), (EN.Certificate.SharedKeys.v04400, maskMove12), (EN.Certificate.SharedKeys.v04330, maskMove52), (EN.Certificate.SharedKeys.v04406, maskMove47), (EN.Certificate.SharedKeys.v04453, maskMove15), (EN.Certificate.SharedKeys.v04479, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (5749293) 33554432, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-445845933830270610350900758663313) 108252924482389992084913215277891584, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00738, maskMove53), (EN.Certificate.SharedKeys.v03817, maskMove54), (EN.Certificate.SharedKeys.v03859, maskMove42), (EN.Certificate.SharedKeys.v04079, maskMove50), (EN.Certificate.SharedKeys.v04161, maskMove43), (EN.Certificate.SharedKeys.v04079, maskMove5), (EN.Certificate.SharedKeys.v04161, maskMove6), (EN.Certificate.SharedKeys.v04324, maskMove7), (EN.Certificate.SharedKeys.v04400, maskMove8), (EN.Certificate.SharedKeys.v04104, maskMove55), (EN.Certificate.SharedKeys.v04186, maskMove46), (EN.Certificate.SharedKeys.v04330, maskMove52), (EN.Certificate.SharedKeys.v04406, maskMove47), (EN.Certificate.SharedKeys.v04330, maskMove13), (EN.Certificate.SharedKeys.v04406, maskMove14), (EN.Certificate.SharedKeys.v04453, maskMove15), (EN.Certificate.SharedKeys.v04479, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-276393) 67108864, #[(⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2727333) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00008, maskMove56), (EN.Certificate.SharedKeys.v00040, maskMove57), (EN.Certificate.SharedKeys.v00087, maskMove58)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3272373) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00010, maskMove0), (EN.Certificate.SharedKeys.v00034, maskMove1), (EN.Certificate.SharedKeys.v00087, maskMove2)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3810611) 67108864, #[(⟨3, 3, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 3, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00024, maskMove1), (EN.Certificate.SharedKeys.v00173, maskMove3), (EN.Certificate.SharedKeys.v00285, maskMove4), (EN.Certificate.SharedKeys.v00477, maskMove5), (EN.Certificate.SharedKeys.v00582, maskMove6)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-192285) 8388608, #[(⟨3, 3, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00034, maskMove1), (EN.Certificate.SharedKeys.v00123, maskMove7), (EN.Certificate.SharedKeys.v00285, maskMove4), (EN.Certificate.SharedKeys.v00400, maskMove8), (EN.Certificate.SharedKeys.v00582, maskMove6)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2760943) 33554432, #[(⟨3, 3, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00022, maskMove1), (EN.Certificate.SharedKeys.v00217, maskMove9), (EN.Certificate.SharedKeys.v00400, maskMove8), (EN.Certificate.SharedKeys.v00477, maskMove5), (EN.Certificate.SharedKeys.v00582, maskMove6)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1142761) 16777216, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00040, maskMove1), (EN.Certificate.SharedKeys.v00130, maskMove7), (EN.Certificate.SharedKeys.v00295, maskMove4), (EN.Certificate.SharedKeys.v00412, maskMove8), (EN.Certificate.SharedKeys.v00598, maskMove6)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5716127) 67108864, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00034, maskMove1), (EN.Certificate.SharedKeys.v00177, maskMove3), (EN.Certificate.SharedKeys.v00295, maskMove4), (EN.Certificate.SharedKeys.v00486, maskMove10), (EN.Certificate.SharedKeys.v00598, maskMove6)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5784317) 33554432, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, maskMove1), (EN.Certificate.SharedKeys.v00236, maskMove9), (EN.Certificate.SharedKeys.v00412, maskMove8), (EN.Certificate.SharedKeys.v00486, maskMove10), (EN.Certificate.SharedKeys.v00598, maskMove6)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (973533) 16777216, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00173, maskMove11), (EN.Certificate.SharedKeys.v00760, maskMove12), (EN.Certificate.SharedKeys.v01114, maskMove13), (EN.Certificate.SharedKeys.v01839, maskMove14), (EN.Certificate.SharedKeys.v02038, maskMove15), (EN.Certificate.SharedKeys.v01287, maskMove16), (EN.Certificate.SharedKeys.v02043, maskMove17), (EN.Certificate.SharedKeys.v02635, maskMove18), (EN.Certificate.SharedKeys.v03025, maskMove19)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4644271) 67108864, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00177, maskMove20), (EN.Certificate.SharedKeys.v00756, maskMove21), (EN.Certificate.SharedKeys.v01114, maskMove13), (EN.Certificate.SharedKeys.v01278, maskMove22), (EN.Certificate.SharedKeys.v02038, maskMove15), (EN.Certificate.SharedKeys.v01843, maskMove23), (EN.Certificate.SharedKeys.v02043, maskMove17), (EN.Certificate.SharedKeys.v02623, maskMove24), (EN.Certificate.SharedKeys.v03025, maskMove19)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4306797) 33554432, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00168, maskMove11), (EN.Certificate.SharedKeys.v01012, maskMove25), (EN.Certificate.SharedKeys.v01843, maskMove23), (EN.Certificate.SharedKeys.v01287, maskMove16), (EN.Certificate.SharedKeys.v02043, maskMove17), (EN.Certificate.SharedKeys.v02516, maskMove26), (EN.Certificate.SharedKeys.v02623, maskMove24), (EN.Certificate.SharedKeys.v02635, maskMove18), (EN.Certificate.SharedKeys.v03025, maskMove19)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (5983851) 67108864, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00170, maskMove11), (EN.Certificate.SharedKeys.v01003, maskMove27), (EN.Certificate.SharedKeys.v01278, maskMove22), (EN.Certificate.SharedKeys.v01839, maskMove14), (EN.Certificate.SharedKeys.v02038, maskMove15), (EN.Certificate.SharedKeys.v02516, maskMove26), (EN.Certificate.SharedKeys.v02623, maskMove24), (EN.Certificate.SharedKeys.v02635, maskMove18), (EN.Certificate.SharedKeys.v03025, maskMove19)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-613305) 33554432, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00130, maskMove7), (EN.Certificate.SharedKeys.v00730, maskMove28), (EN.Certificate.SharedKeys.v00883, maskMove29), (EN.Certificate.SharedKeys.v00944, maskMove30), (EN.Certificate.SharedKeys.v01526, maskMove31), (EN.Certificate.SharedKeys.v00944, maskMove32), (EN.Certificate.SharedKeys.v01526, maskMove33), (EN.Certificate.SharedKeys.v01621, maskMove34), (EN.Certificate.SharedKeys.v01779, maskMove35)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (2416069) 67108864, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00123, maskMove7), (EN.Certificate.SharedKeys.v00756, maskMove36), (EN.Certificate.SharedKeys.v00883, maskMove29), (EN.Certificate.SharedKeys.v01278, maskMove37), (EN.Certificate.SharedKeys.v01526, maskMove31), (EN.Certificate.SharedKeys.v01278, maskMove38), (EN.Certificate.SharedKeys.v01526, maskMove33), (EN.Certificate.SharedKeys.v01698, maskMove39), (EN.Certificate.SharedKeys.v01779, maskMove35)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1690271) 67108864, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00120, maskMove40), (EN.Certificate.SharedKeys.v00805, maskMove41), (EN.Certificate.SharedKeys.v00944, maskMove30), (EN.Certificate.SharedKeys.v01278, maskMove37), (EN.Certificate.SharedKeys.v01526, maskMove31), (EN.Certificate.SharedKeys.v01373, maskMove42), (EN.Certificate.SharedKeys.v01621, maskMove34), (EN.Certificate.SharedKeys.v01698, maskMove39), (EN.Certificate.SharedKeys.v01779, maskMove35)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (1690271) 67108864, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4352145119748149734582312176166734977) 48576533260022579878717058408018608128, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00760, maskMove21), (EN.Certificate.SharedKeys.v03795, maskMove43), (EN.Certificate.SharedKeys.v03967, maskMove44), (EN.Certificate.SharedKeys.v04068, maskMove45), (EN.Certificate.SharedKeys.v04560, maskMove46), (EN.Certificate.SharedKeys.v04751, maskMove47), (EN.Certificate.SharedKeys.v05213, maskMove48), (EN.Certificate.SharedKeys.v05539, maskMove49), (EN.Certificate.SharedKeys.v06459, maskMove50), (EN.Certificate.SharedKeys.v04751, maskMove51), (EN.Certificate.SharedKeys.v05213, maskMove52), (EN.Certificate.SharedKeys.v05539, maskMove53), (EN.Certificate.SharedKeys.v06459, maskMove54), (EN.Certificate.SharedKeys.v07129, maskMove55), (EN.Certificate.SharedKeys.v07497, maskMove56), (EN.Certificate.SharedKeys.v07648, maskMove57), (EN.Certificate.SharedKeys.v08022, maskMove58)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00176
end
