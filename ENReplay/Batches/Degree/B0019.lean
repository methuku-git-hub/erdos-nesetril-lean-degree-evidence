module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import ENReplay.Keys.P014

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3430209) 67108864, degreeTerms% "03110 1;03117 -1;06773 -1;08073 -1;10642 -2;11487 -2;13972 -1;14333 -1;13011 -1;14502 -1;14773 -2;15145 -2;15491 -1;15639 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03117 P000.0098;06773 P000.0115;08073 P000.0100;10642 P000.0116;11487 P000.0102;10642 P000.0117;11487 P000.0104;13972 P000.0118;14333 P000.0106;13011 P000.0119;14502 P000.0108;14773 P000.0120;15145 P000.0110;14773 P000.0132;15145 P000.0130;15491 P000.0122;15639 P000.0114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-121885) 33554432, degreeTerms% "03110 1;03113 -1;08364 -1;10418 -1;10642 -1;11487 -1;11015 -1;13833 -1;13972 -1;14333 -1;11156 -1;14702 -1;14773 -1;15145 -1;11799 -1;15458 -1;15491 -1;15639 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03113 P000.0133;08364 P000.0123;10418 P000.0101;10642 P000.0116;11487 P000.0102;11015 P000.0124;13833 P000.0105;13972 P000.0118;14333 P000.0106;11156 P000.0125;14702 P000.0109;14773 P000.0120;15145 P000.0110;11799 P000.0126;15458 P000.0131;15491 P000.0122;15639 P000.0114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-121885) 33554432, degreeTerms% "03110 1;03113 -1;08364 -1;10418 -1;10642 -1;11487 -1;11015 -1;13833 -1;13972 -1;14333 -1;11156 -1;14702 -1;14773 -1;15145 -1;11799 -1;15458 -1;15491 -1;15639 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03113 P000.0133;08364 P000.0123;10418 P000.0101;10642 P000.0116;11487 P000.0102;11015 P000.0124;13833 P000.0105;13972 P000.0118;14333 P000.0106;11156 P000.0125;14702 P000.0109;14773 P000.0120;15145 P000.0110;11799 P000.0126;15458 P000.0131;15491 P000.0122;15639 P000.0114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03110 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5608933) 67108864, degreeTerms% "03110 1;03111 -1;09167 -1;12881 -1;13011 -1;14502 -1;11156 -2;14702 -2;14773 -2;15145 -2;11799 -1;15458 -1;15491 -1;15639 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03111 P000.0098;09167 P000.0129;12881 P000.0107;13011 P000.0119;14502 P000.0108;11156 P000.0125;14702 P000.0109;14773 P000.0120;15145 P000.0110;11156 P000.0128;14702 P000.0111;14773 P000.0132;15145 P000.0130;11799 P000.0126;15458 P000.0131;15491 P000.0122;15639 P000.0114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (200315) 8388608, degreeTerms% "03126 1;03141 -1;06668 -1;08078 -1;10425 -1;11494 -1;10481 -1;11538 -1;13846 -1;14339 -1;12836 -1;14497 -1;14688 -1;15138 -1;14734 -1;15204 -1;15464 -1;15645 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03141 P000.0098;06668 P000.0099;08078 P000.0100;10425 P000.0101;11494 P000.0102;10481 P000.0103;11538 P000.0104;13846 P000.0105;14339 P000.0106;12836 P000.0107;14497 P000.0134;14688 P000.0109;15138 P000.0110;14734 P000.0111;15204 P000.0130;15464 P000.0131;15645 P000.0114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1341175) 33554432, degreeTerms% "03126 1;03136 -1;06779 -1;08078 -1;10649 -1;11494 -1;10712 -1;11538 -1;13978 -1;14339 -1;12972 -1;14497 -1;14759 -1;15138 -1;14862 -1;15204 -1;15500 -1;15645 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03136 P000.0098;06779 P000.0115;08078 P000.0100;10649 P000.0116;11494 P000.0102;10712 P000.0117;11538 P000.0104;13978 P000.0118;14339 P000.0106;12972 P000.0119;14497 P000.0134;14759 P000.0120;15138 P000.0110;14862 P000.0121;15204 P000.0130;15500 P000.0122;15645 P000.0114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-879207) 16777216, degreeTerms% "03126 1;03132 -1;08371 -1;10425 -1;10649 -1;11494 -1;11033 -1;13846 -1;13978 -1;14339 -1;11135 -1;14688 -1;14759 -1;15138 -1;11809 -1;15464 -1;15500 -1;15645 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03132 P000.0098;08371 P000.0123;10425 P000.0101;10649 P000.0116;11494 P000.0102;11033 P000.0124;13846 P000.0105;13978 P000.0118;14339 P000.0106;11135 P000.0125;14688 P000.0109;14759 P000.0120;15138 P000.0110;11809 P000.0126;15464 P000.0131;15500 P000.0122;15645 P000.0114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2823023) 33554432, degreeTerms% "03126 1;03129 -1;08445 -1;10481 -1;10712 -1;11538 -1;11033 -1;13846 -1;13978 -1;14339 -1;11216 -1;14734 -1;14862 -1;15204 -1;11809 -1;15464 -1;15500 -1;15645 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03129 P000.0098;08445 P000.0127;10481 P000.0103;10712 P000.0117;11538 P000.0104;11033 P000.0124;13846 P000.0105;13978 P000.0118;14339 P000.0106;11216 P000.0128;14734 P000.0111;14862 P000.0121;15204 P000.0130;11809 P000.0126;15464 P000.0131;15500 P000.0122;15645 P000.0114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03126 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (828783) 67108864, degreeTerms% "03126 1;03127 -1;09111 -1;12836 -1;12972 -1;14497 -1;11135 -1;14688 -1;14759 -1;15138 -1;11216 -1;14734 -1;14862 -1;15204 -1;11809 -1;15464 -1;15500 -1;15645 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03127 P000.0098;09111 P000.0129;12836 P000.0107;12972 P000.0119;14497 P000.0134;11135 P000.0125;14688 P000.0109;14759 P000.0120;15138 P000.0110;11216 P000.0128;14734 P000.0111;14862 P000.0121;15204 P000.0130;11809 P000.0126;15464 P000.0131;15500 P000.0122;15645 P000.0114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-965985) 67108864, degreeTerms% "03147 1;03157 -1;06682 -1;08085 -1;10439 -1;11500 -1;10516 -1;11545 -1;13853 -1;14345 -1;12908 -1;14507 -1;14688 -1;15152 -1;14844 -1;15209 -1;15464 -1;15652 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03157 P000.0135;06682 P000.0099;08085 P000.0100;10439 P000.0101;11500 P000.0102;10516 P000.0103;11545 P000.0104;13853 P000.0105;14345 P000.0106;12908 P000.0107;14507 P000.0108;14688 P000.0136;15152 P000.0110;14844 P000.0111;15209 P000.0112;15464 P000.0113;15652 P000.0114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-965985) 67108864, degreeTerms% "03147 1;03157 -1;06682 -1;08085 -1;10439 -1;11500 -1;10516 -1;11545 -1;13853 -1;14345 -1;12908 -1;14507 -1;14688 -1;15152 -1;14844 -1;15209 -1;15464 -1;15652 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03157 P000.0135;06682 P000.0099;08085 P000.0100;10439 P000.0101;11500 P000.0102;10516 P000.0103;11545 P000.0104;13853 P000.0105;14345 P000.0106;12908 P000.0107;14507 P000.0108;14688 P000.0136;15152 P000.0110;14844 P000.0111;15209 P000.0112;15464 P000.0113;15652 P000.0114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4238675) 67108864, degreeTerms% "03147 1;03153 -1;08344 -1;10439 -2;11500 -1;11002 -1;13853 -2;14345 -1;11122 -1;14688 -2;15152 -1;11793 -1;15464 -2;15652 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03153 P000.0098;08344 P000.0123;10439 P000.0101;10439 P000.0116;11500 P000.0102;11002 P000.0124;13853 P000.0105;13853 P000.0118;14345 P000.0106;11122 P000.0125;14688 P000.0136;14688 P000.0120;15152 P000.0110;11793 P000.0126;15464 P000.0113;15464 P000.0122;15652 P000.0114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5834235) 67108864, degreeTerms% "03147 1;03150 -1;08452 -1;10516 -2;11545 -1;11002 -1;13853 -2;14345 -1;11250 -1;14844 -2;15209 -1;11793 -1;15464 -2;15652 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03150 P000.0098;08452 P000.0127;10516 P000.0103;10516 P000.0117;11545 P000.0104;11002 P000.0124;13853 P000.0105;13853 P000.0118;14345 P000.0106;11250 P000.0128;14844 P000.0111;14844 P000.0121;15209 P000.0112;11793 P000.0126;15464 P000.0113;15464 P000.0122;15652 P000.0114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03147 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3067921) 33554432, degreeTerms% "03147 1;03148 -1;09161 -1;12908 -2;14507 -1;11122 -1;14688 -2;15152 -1;11250 -1;14844 -2;15209 -1;11793 -1;15464 -2;15652 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03148 P000.0098;09161 P000.0129;12908 P000.0107;12908 P000.0119;14507 P000.0108;11122 P000.0125;14688 P000.0136;14688 P000.0120;15152 P000.0110;11250 P000.0128;14844 P000.0111;14844 P000.0121;15209 P000.0112;11793 P000.0126;15464 P000.0113;15464 P000.0122;15652 P000.0114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-642057) 16777216, degreeTerms% "03163 1;03170 -1;06689 -1;08090 -1;10460 -1;11505 -2;10495 -1;13860 -1;14350 -1;12915 -1;14516 -1;14713 -1;15169 -2;14745 -1;15474 -1;15658 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03170 P000.0137;06689 P000.0099;08090 P000.0100;10460 P000.0101;11505 P000.0102;10495 P000.0103;11505 P000.0138;13860 P000.0105;14350 P000.0106;12915 P000.0107;14516 P000.0108;14713 P000.0109;15169 P000.0110;14745 P000.0139;15169 P000.0140;15474 P000.0113;15658 P000.0114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-642057) 16777216, degreeTerms% "03163 1;03170 -1;06689 -1;08090 -1;10495 -1;11505 -2;10460 -1;13860 -1;14350 -1;12915 -1;14516 -1;14745 -1;15169 -2;14713 -1;15474 -1;15658 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03170 P000.0137;06689 P000.0099;08090 P000.0100;10460 P000.0101;11505 P000.0102;10495 P000.0103;11505 P000.0138;13860 P000.0105;14350 P000.0106;12915 P000.0107;14516 P000.0108;14713 P000.0109;15169 P000.0110;14745 P000.0139;15169 P000.0140;15474 P000.0113;15658 P000.0114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1608877) 33554432, degreeTerms% "03163 1;03166 -1;08378 -1;10460 -1;10495 -1;11505 -1;11021 -1;13860 -2;14350 -1;11163 -1;14713 -1;14745 -1;15169 -1;11804 -1;15474 -2;15658 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03166 P000.0137;08378 P000.0123;10460 P000.0101;10495 P000.0116;11505 P000.0102;11021 P000.0124;13860 P000.0105;13860 P000.0141;14350 P000.0106;11163 P000.0125;14713 P000.0109;14745 P000.0120;15169 P000.0110;11804 P000.0126;15474 P000.0113;15474 P000.0142;15658 P000.0114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1608877) 33554432, degreeTerms% "03163 1;03166 -1;08378 -1;10495 -1;10460 -1;11505 -1;11021 -1;13860 -2;14350 -1;11163 -1;14745 -1;14713 -1;15169 -1;11804 -1;15474 -2;15658 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03166 P000.0137;08378 P000.0123;10460 P000.0101;10495 P000.0116;11505 P000.0102;11021 P000.0124;13860 P000.0105;13860 P000.0141;14350 P000.0106;11163 P000.0125;14713 P000.0109;14745 P000.0120;15169 P000.0110;11804 P000.0126;15474 P000.0113;15474 P000.0142;15658 P000.0114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03163 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3659123) 33554432, degreeTerms% "03163 1;03164 -1;09173 -1;12915 -2;14516 -1;11163 -2;14713 -2;14745 -2;15169 -2;11804 -1;15474 -2;15658 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03164 P000.0098;09173 P000.0129;12915 P000.0107;12915 P000.0143;14516 P000.0108;11163 P000.0125;14713 P000.0109;14745 P000.0120;15169 P000.0110;11163 P000.0144;14745 P000.0139;14713 P000.0121;15169 P000.0140;11804 P000.0126;15474 P000.0113;15474 P000.0142;15658 P000.0114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-915957) 67108864, degreeTerms% "03176 1;03191 -1;06696 -1;08094 -1;10467 -1;11512 -1;10523 -1;11556 -1;13867 -1;14355 -1;12894 -1;14512 -1;14709 -1;15162 -1;14837 -1;15215 -1;15481 -1;15663 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03191 P000.0098;06696 P000.0099;08094 P000.0100;10467 P000.0101;11512 P000.0102;10523 P000.0103;11556 P000.0104;13867 P000.0105;14355 P000.0106;12894 P000.0107;14512 P000.0108;14709 P000.0109;15162 P000.0110;14837 P000.0111;15215 P000.0112;15481 P000.0113;15663 P000.0114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1385985) 16777216, degreeTerms% "03176 1;03186 -1;06722 -1;08094 -1;10544 -1;11512 -1;10565 -1;11556 -1;13939 -1;14355 -1;12861 -1;14512 -1;14741 -1;15162 -1;14766 -1;15215 -1;15496 -1;15663 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03186 P000.0098;06722 P000.0115;08094 P000.0100;10544 P000.0116;11512 P000.0102;10565 P000.0117;11556 P000.0104;13939 P000.0118;14355 P000.0106;12861 P000.0119;14512 P000.0108;14741 P000.0145;15162 P000.0110;14766 P000.0121;15215 P000.0112;15496 P000.0122;15663 P000.0114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-375481) 8388608, degreeTerms% "03176 1;03182 -1;08385 -1;10467 -1;10544 -1;11512 -1;11040 -1;13867 -1;13939 -1;14355 -1;11142 -1;14709 -1;14741 -1;15162 -1;11815 -1;15481 -1;15496 -1;15663 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03182 P000.0098;08385 P000.0123;10467 P000.0101;10544 P000.0116;11512 P000.0102;11040 P000.0124;13867 P000.0105;13939 P000.0118;14355 P000.0106;11142 P000.0125;14709 P000.0109;14741 P000.0145;15162 P000.0110;11815 P000.0126;15481 P000.0113;15496 P000.0122;15663 P000.0114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-8617243) 67108864, degreeTerms% "03176 1;03179 -1;08458 -1;10523 -1;10565 -1;11556 -1;11040 -1;13867 -1;13939 -1;14355 -1;11223 -1;14837 -1;14766 -1;15215 -1;11815 -1;15481 -1;15496 -1;15663 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03179 P000.0098;08458 P000.0127;10523 P000.0103;10565 P000.0117;11556 P000.0104;11040 P000.0124;13867 P000.0105;13939 P000.0118;14355 P000.0106;11223 P000.0144;14837 P000.0111;14766 P000.0121;15215 P000.0112;11815 P000.0126;15481 P000.0113;15496 P000.0122;15663 P000.0114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03176 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-638143) 33554432, degreeTerms% "03176 1;03177 -1;09118 -1;12894 -1;12861 -1;14512 -1;11142 -1;14709 -1;14741 -1;15162 -1;11223 -1;14837 -1;14766 -1;15215 -1;11815 -1;15481 -1;15496 -1;15663 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03177 P000.0098;09118 P000.0146;12894 P000.0107;12861 P000.0119;14512 P000.0108;11142 P000.0125;14709 P000.0109;14741 P000.0145;15162 P000.0110;11223 P000.0144;14837 P000.0111;14766 P000.0121;15215 P000.0112;11815 P000.0126;15481 P000.0113;15496 P000.0122;15663 P000.0114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-541681) 67108864, degreeTerms% "03197 1;03212 -1;06703 -1;08101 -1;10446 -1;11518 -1;10502 -1;11563 -1;13874 -1;14361 -1;12922 -1;14520 -1;14695 -1;15183 -1;14794 -1;15233 -1;15427 -1;15670 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03212 P000.0098;06703 P000.0099;08101 P000.0100;10446 P000.0101;11518 P000.0102;10502 P000.0103;11563 P000.0104;13874 P000.0105;14361 P000.0106;12922 P000.0107;14520 P000.0108;14695 P000.0136;15183 P000.0110;14794 P000.0139;15233 P000.0112;15427 P000.0113;15670 P000.0114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-280465) 33554432, degreeTerms% "03197 1;03207 -1;06786 -1;08101 -1;10628 -1;11518 -1;10670 -1;11563 -1;13985 -1;14361 -1;13017 -1;14520 -1;14727 -1;15183 -1;14819 -1;15233 -1;15434 -1;15670 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03207 P000.0098;06786 P000.0115;08101 P000.0100;10628 P000.0116;11518 P000.0102;10670 P000.0117;11563 P000.0104;13985 P000.0118;14361 P000.0106;13017 P000.0119;14520 P000.0108;14727 P000.0120;15183 P000.0110;14819 P000.0132;15233 P000.0112;15434 P000.0122;15670 P000.0114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2824489) 67108864, degreeTerms% "03197 1;03203 -1;08350 -1;10446 -1;10628 -1;11518 -1;10976 -1;13874 -1;13985 -1;14361 -1;11082 -1;14695 -1;14727 -1;15183 -1;11776 -1;15427 -1;15434 -1;15670 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03203 P000.0098;08350 P000.0123;10446 P000.0101;10628 P000.0116;11518 P000.0102;10976 P000.0124;13874 P000.0105;13985 P000.0118;14361 P000.0106;11082 P000.0125;14695 P000.0136;14727 P000.0120;15183 P000.0110;11776 P000.0126;15427 P000.0113;15434 P000.0122;15670 P000.0114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-156873) 67108864, degreeTerms% "03197 1;03200 -1;08404 -1;10502 -1;10670 -1;11563 -1;10976 -1;13874 -1;13985 -1;14361 -1;11108 -1;14794 -1;14819 -1;15233 -1;11776 -1;15427 -1;15434 -1;15670 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03200 P000.0098;08404 P000.0127;10502 P000.0103;10670 P000.0117;11563 P000.0104;10976 P000.0124;13874 P000.0105;13985 P000.0118;14361 P000.0106;11108 P000.0128;14794 P000.0139;14819 P000.0132;15233 P000.0112;11776 P000.0126;15427 P000.0113;15434 P000.0122;15670 P000.0114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03197 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3228897) 67108864, degreeTerms% "03197 1;03198 -1;09147 -1;12922 -1;13017 -1;14520 -1;11082 -1;14695 -1;14727 -1;15183 -1;11108 -1;14794 -1;14819 -1;15233 -1;11776 -1;15427 -1;15434 -1;15670 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03198 P000.0098;09147 P000.0129;12922 P000.0107;13017 P000.0119;14520 P000.0108;11082 P000.0125;14695 P000.0136;14727 P000.0120;15183 P000.0110;11108 P000.0128;14794 P000.0139;14819 P000.0132;15233 P000.0112;11776 P000.0126;15427 P000.0113;15434 P000.0122;15670 P000.0114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-502949) 67108864, degreeTerms% "03218 1;03229 -1;06710 -1;08107 -1;10530 -2;11577 -2;13933 -1;14374 -1;12830 -1;14491 -1;14720 -2;15197 -2;15485 -1;15677 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03229 P000.0098;06710 P000.0099;08107 P000.0100;10530 P000.0101;11577 P000.0102;10530 P000.0103;11577 P000.0104;13933 P000.0105;14374 P000.0106;12830 P000.0107;14491 P000.0134;14720 P000.0109;15197 P000.0110;14720 P000.0111;15197 P000.0130;15485 P000.0131;15677 P000.0114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5388297) 67108864, degreeTerms% "03218 1;03225 -1;06793 -1;08107 -1;10719 -2;11577 -2;14006 -1;14374 -1;12960 -1;14491 -1;14858 -2;15197 -2;15506 -1;15677 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03225 P000.0098;06793 P000.0115;08107 P000.0100;10719 P000.0116;11577 P000.0102;10719 P000.0117;11577 P000.0104;14006 P000.0118;14374 P000.0106;12960 P000.0119;14491 P000.0134;14858 P000.0145;15197 P000.0110;14858 P000.0121;15197 P000.0130;15506 P000.0122;15677 P000.0114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2738699) 67108864, degreeTerms% "03218 1;03221 -1;08465 -1;10530 -1;10719 -1;11577 -1;11065 -1;13933 -1;14006 -1;14374 -1;11196 -1;14720 -1;14858 -1;15197 -1;11822 -1;15485 -1;15506 -1;15677 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03221 P000.0133;08465 P000.0123;10530 P000.0101;10719 P000.0116;11577 P000.0102;11065 P000.0124;13933 P000.0105;14006 P000.0118;14374 P000.0106;11196 P000.0125;14720 P000.0109;14858 P000.0145;15197 P000.0110;11822 P000.0126;15485 P000.0131;15506 P000.0122;15677 P000.0114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2738699) 67108864, degreeTerms% "03218 1;03221 -1;08465 -1;10530 -1;10719 -1;11577 -1;11065 -1;13933 -1;14006 -1;14374 -1;11196 -1;14720 -1;14858 -1;15197 -1;11822 -1;15485 -1;15506 -1;15677 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03221 P000.0133;08465 P000.0123;10530 P000.0101;10719 P000.0116;11577 P000.0102;11065 P000.0124;13933 P000.0105;14006 P000.0118;14374 P000.0106;11196 P000.0125;14720 P000.0109;14858 P000.0145;15197 P000.0110;11822 P000.0126;15485 P000.0131;15506 P000.0122;15677 P000.0114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03218 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-707695) 33554432, degreeTerms% "03218 1;03219 -1;09088 -1;12830 -1;12960 -1;14491 -1;11196 -2;14720 -2;14858 -2;15197 -2;11822 -1;15485 -1;15506 -1;15677 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03219 P000.0098;09088 P000.0129;12830 P000.0107;12960 P000.0119;14491 P000.0134;11196 P000.0125;14720 P000.0109;14858 P000.0145;15197 P000.0110;11196 P000.0128;14720 P000.0111;14858 P000.0121;15197 P000.0130;11822 P000.0126;15485 P000.0131;15506 P000.0122;15677 P000.0114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-405505) 67108864, degreeTerms% "03234 1;03241 -1;06729 -1;08118 -1;10572 -2;11583 -2;13946 -1;14379 -1;12849 -1;14507 -1;14759 -2;15209 -2;15500 -1;15683 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03241 P000.0135;06729 P000.0099;08118 P000.0100;10572 P000.0101;11583 P000.0102;10572 P000.0103;11583 P000.0104;13946 P000.0105;14379 P000.0106;12849 P000.0107;14507 P000.0134;14759 P000.0109;15209 P000.0110;14759 P000.0111;15209 P000.0130;15500 P000.0131;15683 P000.0114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-405505) 67108864, degreeTerms% "03234 1;03241 -1;06729 -1;08118 -1;10572 -2;11583 -2;13946 -1;14379 -1;12849 -1;14507 -1;14759 -2;15209 -2;15500 -1;15683 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03241 P000.0135;06729 P000.0099;08118 P000.0100;10572 P000.0101;11583 P000.0102;10572 P000.0103;11583 P000.0104;13946 P000.0105;14379 P000.0106;12849 P000.0107;14507 P000.0134;14759 P000.0109;15209 P000.0110;14759 P000.0111;15209 P000.0130;15500 P000.0131;15683 P000.0114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157567) 67108864, degreeTerms% "03234 1;03237 -1;08472 -1;10572 -2;11583 -1;11071 -1;13946 -2;14379 -1;11203 -1;14759 -2;15209 -1;11827 -1;15500 -2;15683 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03237 P000.0133;08472 P000.0123;10572 P000.0101;10572 P000.0116;11583 P000.0102;11071 P000.0124;13946 P000.0105;13946 P000.0118;14379 P000.0106;11203 P000.0125;14759 P000.0109;14759 P000.0145;15209 P000.0110;11827 P000.0126;15500 P000.0131;15500 P000.0147;15683 P000.0114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1157567) 67108864, degreeTerms% "03234 1;03237 -1;08472 -1;10572 -2;11583 -1;11071 -1;13946 -2;14379 -1;11203 -1;14759 -2;15209 -1;11827 -1;15500 -2;15683 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03237 P000.0133;08472 P000.0123;10572 P000.0101;10572 P000.0116;11583 P000.0102;11071 P000.0124;13946 P000.0105;13946 P000.0118;14379 P000.0106;11203 P000.0125;14759 P000.0109;14759 P000.0145;15209 P000.0110;11827 P000.0126;15500 P000.0131;15500 P000.0147;15683 P000.0114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03234 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1795691) 67108864, degreeTerms% "03234 1;03235 -1;09094 -1;12849 -2;14507 -1;11203 -2;14759 -4;15209 -2;11827 -1;15500 -2;15683 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03235 P000.0098;09094 P000.0129;12849 P000.0107;12849 P000.0119;14507 P000.0134;11203 P000.0125;14759 P000.0109;14759 P000.0145;15209 P000.0110;11203 P000.0128;14759 P000.0111;14759 P000.0121;15209 P000.0130;11827 P000.0126;15500 P000.0131;15500 P000.0147;15683 P000.0114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-460757) 8388608, degreeTerms% "03246 1;03257 -1;06735 -1;08127 -1;10551 -2;11588 -2;13952 -1;14383 -1;12868 -1;14526 -1;14752 -2;15226 -2;15440 -1;15688 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03257 P000.0098;06735 P000.0099;08127 P000.0100;10551 P000.0101;11588 P000.0102;10551 P000.0103;11588 P000.0104;13952 P000.0105;14383 P000.0106;12868 P000.0107;14526 P000.0134;14752 P000.0109;15226 P000.0110;14752 P000.0111;15226 P000.0130;15440 P000.0113;15688 P000.0114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3503795) 33554432, degreeTerms% "03246 1;03253 -1;06799 -1;08127 -1;10677 -2;11588 -2;14012 -1;14383 -1;12979 -1;14526 -1;14805 -2;15226 -2;15446 -1;15688 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03253 P000.0098;06799 P000.0115;08127 P000.0100;10677 P000.0116;11588 P000.0102;10677 P000.0117;11588 P000.0104;14012 P000.0118;14383 P000.0106;12979 P000.0119;14526 P000.0134;14805 P000.0120;15226 P000.0110;14805 P000.0132;15226 P000.0130;15446 P000.0122;15688 P000.0114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1031037) 33554432, degreeTerms% "03246 1;03249 -1;08411 -1;10551 -1;10677 -1;11588 -1;10989 -1;13952 -1;14012 -1;14383 -1;11095 -1;14752 -1;14805 -1;15226 -1;11782 -1;15440 -1;15446 -1;15688 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03249 P000.0133;08411 P000.0123;10551 P000.0101;10677 P000.0116;11588 P000.0102;10989 P000.0124;13952 P000.0105;14012 P000.0118;14383 P000.0106;11095 P000.0125;14752 P000.0109;14805 P000.0120;15226 P000.0110;11782 P000.0126;15440 P000.0113;15446 P000.0122;15688 P000.0114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1031037) 33554432, degreeTerms% "03246 1;03249 -1;08411 -1;10551 -1;10677 -1;11588 -1;10989 -1;13952 -1;14012 -1;14383 -1;11095 -1;14752 -1;14805 -1;15226 -1;11782 -1;15440 -1;15446 -1;15688 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03249 P000.0133;08411 P000.0123;10551 P000.0101;10677 P000.0116;11588 P000.0102;10989 P000.0124;13952 P000.0105;14012 P000.0118;14383 P000.0106;11095 P000.0125;14752 P000.0109;14805 P000.0120;15226 P000.0110;11782 P000.0126;15440 P000.0113;15446 P000.0122;15688 P000.0114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03246 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (259717) 8388608, degreeTerms% "03246 1;03247 -1;09105 -1;12868 -1;12979 -1;14526 -1;11095 -2;14752 -2;14805 -2;15226 -2;11782 -1;15440 -1;15446 -1;15688 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03247 P000.0098;09105 P000.0129;12868 P000.0107;12979 P000.0119;14526 P000.0134;11095 P000.0125;14752 P000.0109;14805 P000.0120;15226 P000.0110;11095 P000.0128;14752 P000.0111;14805 P000.0132;15226 P000.0130;11782 P000.0126;15440 P000.0113;15446 P000.0122;15688 P000.0114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1206361) 67108864, degreeTerms% "03262 1;03269 -1;06805 -1;08133 -1;10656 -2;11595 -2;14025 -1;14389 -1;13024 -1;14532 -1;14780 -2;15250 -2;15422 -1;15694 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03269 P000.0135;06805 P000.0099;08133 P000.0100;10656 P000.0101;11595 P000.0102;10656 P000.0103;11595 P000.0104;14025 P000.0105;14389 P000.0106;13024 P000.0107;14532 P000.0108;14780 P000.0136;15250 P000.0110;14780 P000.0139;15250 P000.0130;15422 P000.0113;15694 P000.0114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1206361) 67108864, degreeTerms% "03262 1;03269 -1;06805 -1;08133 -1;10656 -2;11595 -2;14025 -1;14389 -1;13024 -1;14532 -1;14780 -2;15250 -2;15422 -1;15694 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03269 P000.0135;06805 P000.0099;08133 P000.0100;10656 P000.0101;11595 P000.0102;10656 P000.0103;11595 P000.0104;14025 P000.0105;14389 P000.0106;13024 P000.0107;14532 P000.0108;14780 P000.0136;15250 P000.0110;14780 P000.0139;15250 P000.0130;15422 P000.0113;15694 P000.0114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (548623) 67108864, degreeTerms% "03262 1;03265 -1;08392 -1;10656 -2;11595 -1;10971 -1;14025 -2;14389 -1;11076 -1;14780 -2;15250 -1;11772 -1;15422 -2;15694 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03265 P000.0133;08392 P000.0123;10656 P000.0101;10656 P000.0116;11595 P000.0102;10971 P000.0124;14025 P000.0105;14025 P000.0118;14389 P000.0106;11076 P000.0125;14780 P000.0136;14780 P000.0120;15250 P000.0110;11772 P000.0126;15422 P000.0113;15422 P000.0122;15694 P000.0114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (548623) 67108864, degreeTerms% "03262 1;03265 -1;08392 -1;10656 -2;11595 -1;10971 -1;14025 -2;14389 -1;11076 -1;14780 -2;15250 -1;11772 -1;15422 -2;15694 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03265 P000.0133;08392 P000.0123;10656 P000.0101;10656 P000.0116;11595 P000.0102;10971 P000.0124;14025 P000.0105;14025 P000.0118;14389 P000.0106;11076 P000.0125;14780 P000.0136;14780 P000.0120;15250 P000.0110;11772 P000.0126;15422 P000.0113;15422 P000.0122;15694 P000.0114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03262 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1961849) 67108864, degreeTerms% "03262 1;03263 -1;09142 -1;13024 -2;14532 -1;11076 -2;14780 -4;15250 -2;11772 -1;15422 -2;15694 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03263 P000.0098;09142 P000.0129;13024 P000.0107;13024 P000.0119;14532 P000.0108;11076 P000.0125;14780 P000.0136;14780 P000.0120;15250 P000.0110;11076 P000.0128;14780 P000.0139;14780 P000.0132;15250 P000.0130;11772 P000.0126;15422 P000.0113;15422 P000.0122;15694 P000.0114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03274 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4289311) 67108864, degreeTerms% "03274 1;03281 -1;06811 -1;08137 -1;10726 -2;11606 -2;14051 -1;14399 -1;13189 -1;14539 -1;14880 -2;15260 -2;15509 -1;15699 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03281 P000.0148;06811 P000.0149;08137 P000.0150;10726 P000.0151;11606 P000.0152;10726 P000.0153;11606 P000.0154;14051 P000.0155;14399 P000.0156;13189 P000.0157;14539 P000.0158;14880 P000.0159;15260 P000.0160;14880 P000.0161;15260 P000.0162;15509 P000.0163;15699 P000.0164"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4289311) 67108864, degreeTerms% "03274 1;03281 -1;06811 -1;08137 -1;10726 -2;11606 -2;14051 -1;14399 -1;13189 -1;14539 -1;14880 -2;15260 -2;15509 -1;15699 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03274 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-649999) 16777216, degreeTerms% "03274 1;03277 -1;09028 -1;10726 -2;11606 -1;13389 -1;14051 -2;14399 -1;14025 -1;14880 -2;15260 -1;15422 -1;15509 -2;15699 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03277 P000.0165;09028 P000.0166;10726 P000.0151;10726 P000.0167;11606 P000.0152;13389 P000.0168;14051 P000.0155;14051 P000.0169;14399 P000.0156;14025 P000.0170;14880 P000.0159;14880 P000.0171;15260 P000.0160;15422 P000.0172;15509 P000.0163;15509 P000.0173;15699 P000.0164"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-649999) 16777216, degreeTerms% "03274 1;03277 -1;09028 -1;10726 -2;11606 -1;13389 -1;14051 -2;14399 -1;14025 -1;14880 -2;15260 -1;15422 -1;15509 -2;15699 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03274 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3966047) 67108864, degreeTerms% "03274 1;03275 -1;12084 -1;13189 -2;14539 -1;14025 -2;14880 -4;15260 -2;15422 -1;15509 -2;15699 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03275 P000.0174;12084 P000.0175;13189 P000.0157;13189 P000.0176;14539 P000.0158;14025 P000.0170;14880 P000.0159;14880 P000.0171;15260 P000.0160;14025 P000.0177;14880 P000.0161;14880 P000.0178;15260 P000.0162;15422 P000.0172;15509 P000.0163;15509 P000.0173;15699 P000.0164"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3456499) 67108864, degreeTerms% "03286 1;03301 -1;06817 -1;08141 -1;10733 -1;11611 -1;10738 -1;11617 -1;14057 -1;14403 -1;13195 -1;14542 -1;14887 -1;15264 -1;14906 -1;15271 -1;15520 -1;15709 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03301 P000.0174;06817 P000.0149;08141 P000.0150;10733 P000.0151;11611 P000.0152;10738 P000.0153;11617 P000.0154;14057 P000.0155;14403 P000.0156;13195 P000.0157;14542 P000.0179;14887 P000.0159;15264 P000.0160;14906 P000.0161;15271 P000.0180;15520 P000.0163;15709 P000.0164"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3118189) 67108864, degreeTerms% "03286 1;03296 -1;06836 -1;08141 -1;10759 -1;11611 -1;10766 -1;11617 -1;14076 -1;14403 -1;13220 -1;14542 -1;14913 -1;15264 -1;14927 -1;15271 -1;15533 -1;15709 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03296 P000.0174;06836 P000.0181;08141 P000.0150;10759 P000.0167;11611 P000.0152;10766 P000.0182;11617 P000.0154;14076 P000.0169;14403 P000.0156;13220 P000.0176;14542 P000.0179;14913 P000.0171;15264 P000.0160;14927 P000.0178;15271 P000.0180;15533 P000.0173;15709 P000.0164"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1840641) 67108864, degreeTerms% "03286 1;03292 -1;08935 -1;10733 -1;10759 -1;11611 -1;13394 -1;14057 -1;14076 -1;14403 -1;13874 -1;14887 -1;14913 -1;15264 -1;15427 -1;15520 -1;15533 -1;15709 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03292 P000.0174;08935 P000.0166;10733 P000.0151;10759 P000.0167;11611 P000.0152;13394 P000.0168;14057 P000.0155;14076 P000.0169;14403 P000.0156;13874 P000.0170;14887 P000.0159;14913 P000.0171;15264 P000.0160;15427 P000.0172;15520 P000.0163;15533 P000.0173;15709 P000.0164"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2709673) 67108864, degreeTerms% "03286 1;03289 -1;09034 -1;10738 -1;10766 -1;11617 -1;13394 -1;14057 -1;14076 -1;14403 -1;14031 -1;14906 -1;14927 -1;15271 -1;15427 -1;15520 -1;15533 -1;15709 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03289 P000.0174;09034 P000.0183;10738 P000.0153;10766 P000.0182;11617 P000.0154;13394 P000.0168;14057 P000.0155;14076 P000.0169;14403 P000.0156;14031 P000.0177;14906 P000.0161;14927 P000.0178;15271 P000.0180;15427 P000.0172;15520 P000.0163;15533 P000.0173;15709 P000.0164"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03286 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1140611) 16777216, degreeTerms% "03286 1;03287 -1;12089 -1;13195 -1;13220 -1;14542 -1;13874 -1;14887 -1;14913 -1;15264 -1;14031 -1;14906 -1;14927 -1;15271 -1;15427 -1;15520 -1;15533 -1;15709 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03287 P000.0174;12089 P000.0175;13195 P000.0157;13220 P000.0176;14542 P000.0179;13874 P000.0170;14887 P000.0159;14913 P000.0171;15264 P000.0160;14031 P000.0177;14906 P000.0161;14927 P000.0178;15271 P000.0180;15427 P000.0172;15520 P000.0163;15533 P000.0173;15709 P000.0164"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (148665) 33554432, degreeTerms% "03307 1;03318 -1;06824 -1;08147 -1;10752 -2;11624 -2;14070 -1;14409 -1;13145 -1;14542 -1;14899 -2;15271 -2;15527 -1;15716 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03318 P000.0174;06824 P000.0149;08147 P000.0150;10752 P000.0151;11624 P000.0152;10752 P000.0153;11624 P000.0154;14070 P000.0155;14409 P000.0156;13145 P000.0157;14542 P000.0158;14899 P000.0159;15271 P000.0160;14899 P000.0161;15271 P000.0162;15527 P000.0163;15716 P000.0164"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-128771) 8388608, degreeTerms% "03307 1;03314 -1;06843 -1;08147 -1;10773 -2;11624 -2;14083 -1;14409 -1;13208 -1;14542 -1;14920 -2;15271 -2;15540 -1;15716 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03314 P000.0174;06843 P000.0181;08147 P000.0150;10773 P000.0167;11624 P000.0152;10773 P000.0182;11624 P000.0154;14083 P000.0169;14409 P000.0156;13208 P000.0176;14542 P000.0158;14920 P000.0171;15271 P000.0160;14920 P000.0178;15271 P000.0162;15540 P000.0173;15716 P000.0164"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1778699) 67108864, degreeTerms% "03307 1;03310 -1;09041 -1;10752 -1;10773 -1;11624 -1;13401 -1;14070 -1;14083 -1;14409 -1;13985 -1;14899 -1;14920 -1;15271 -1;15434 -1;15527 -1;15540 -1;15716 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03310 P000.0165;09041 P000.0166;10752 P000.0151;10773 P000.0167;11624 P000.0152;13401 P000.0168;14070 P000.0155;14083 P000.0169;14409 P000.0156;13985 P000.0170;14899 P000.0159;14920 P000.0171;15271 P000.0160;15434 P000.0172;15527 P000.0163;15540 P000.0173;15716 P000.0164"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1778699) 67108864, degreeTerms% "03307 1;03310 -1;09041 -1;10752 -1;10773 -1;11624 -1;13401 -1;14070 -1;14083 -1;14409 -1;13985 -1;14899 -1;14920 -1;15271 -1;15434 -1;15527 -1;15540 -1;15716 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03307 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-301321) 67108864, degreeTerms% "03307 1;03308 -1;12036 -1;13145 -1;13208 -1;14542 -1;13985 -2;14899 -2;14920 -2;15271 -2;15434 -1;15527 -1;15540 -1;15716 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03308 P000.0174;12036 P000.0175;13145 P000.0157;13208 P000.0176;14542 P000.0158;13985 P000.0170;14899 P000.0159;14920 P000.0171;15271 P000.0160;13985 P000.0177;14899 P000.0161;14920 P000.0178;15271 P000.0162;15434 P000.0172;15527 P000.0163;15540 P000.0173;15716 P000.0164"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows01264
end
