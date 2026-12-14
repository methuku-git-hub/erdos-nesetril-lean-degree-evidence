module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size7Part000
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P029

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-215129) 16777216, degreeTerms% "03718 1;03719 -1;12162 -1;14064 -1;14268 -2;15300 -2;15406 -1;15749 -1;14345 -1;15515 -1;15652 -2;15838 -2;15879 -1;15916 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03719 P000.0281;12162 P000.0282;14064 P000.0260;14268 P000.0283;15300 P000.0290;14268 P000.0275;15300 P000.0296;15406 P000.0276;15749 P000.0263;14345 P000.0284;15515 P000.0268;15652 P000.0285;15838 P000.0269;15652 P000.0279;15838 P000.0292;15879 P000.0280;15916 P000.0271"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03718 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-215129) 16777216, degreeTerms% "03718 1;03719 -1;12162 -1;14064 -1;14268 -2;15300 -2;15406 -1;15749 -1;14345 -1;15515 -1;15652 -2;15838 -2;15879 -1;15916 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03719 P000.0281;12162 P000.0282;14064 P000.0260;14268 P000.0283;15300 P000.0290;14268 P000.0275;15300 P000.0296;15406 P000.0276;15749 P000.0263;14345 P000.0284;15515 P000.0268;15652 P000.0285;15838 P000.0269;15652 P000.0279;15838 P000.0292;15879 P000.0280;15916 P000.0271"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-459185) 33554432, degreeTerms% "03730 1;03740 -1;09425 -1;11700 -1;11718 -1;11933 -1;14076 -1;15314 -1;15338 -1;15755 -1;14202 -1;15371 -1;15395 -1;15784 -1;15533 -1;15848 -1;15861 -1;15920 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03740 P000.0255;09425 P000.0256;11700 P000.0257;11718 P000.0258;11933 P000.0259;14076 P000.0260;15314 P000.0290;15338 P000.0296;15755 P000.0263;14202 P000.0264;15371 P000.0291;15395 P000.0297;15784 P000.0267;15533 P000.0268;15848 P000.0269;15861 P000.0292;15920 P000.0271"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-459185) 33554432, degreeTerms% "03730 1;03740 -1;09425 -1;11700 -1;11718 -1;11933 -1;14076 -1;15314 -1;15338 -1;15755 -1;14202 -1;15371 -1;15395 -1;15784 -1;15533 -1;15848 -1;15861 -1;15920 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03740 P000.0255;09425 P000.0256;11700 P000.0257;11718 P000.0258;11933 P000.0259;14076 P000.0260;15314 P000.0290;15338 P000.0296;15755 P000.0263;14202 P000.0264;15371 P000.0291;15395 P000.0297;15784 P000.0267;15533 P000.0268;15848 P000.0269;15861 P000.0292;15920 P000.0271"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2725051) 67108864, degreeTerms% "03730 1;03736 -1;09481 -1;11718 -2;11933 -1;14248 -1;15338 -2;15755 -1;14321 -1;15395 -2;15784 -1;15639 -1;15861 -2;15920 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03736 P000.0272;09481 P000.0273;11718 P000.0258;11718 P000.0274;11933 P000.0259;14248 P000.0275;15338 P000.0296;15338 P003.1156;15755 P000.0263;14321 P000.0277;15395 P000.0297;15395 P003.1157;15784 P000.0267;15639 P000.0279;15861 P000.0292;15861 P000.0298;15920 P000.0271"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1236893) 33554432, degreeTerms% "03730 1;03733 -1;12143 -1;14076 -2;15314 -1;14248 -1;15338 -2;15755 -1;14333 -1;15533 -2;15848 -1;15639 -1;15861 -2;15920 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03733 P000.0272;12143 P000.0282;14076 P000.0260;14076 P000.0283;15314 P000.0290;14248 P000.0275;15338 P000.0296;15338 P003.1156;15755 P000.0263;14333 P000.0284;15533 P000.0268;15533 P000.0285;15848 P000.0269;15639 P000.0279;15861 P000.0292;15861 P000.0298;15920 P000.0271"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03730 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-218851) 33554432, degreeTerms% "03730 1;03731 -1;12229 -1;14202 -2;15371 -1;14321 -1;15395 -2;15784 -1;14333 -1;15533 -2;15848 -1;15639 -1;15861 -2;15920 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03731 P000.0272;12229 P000.0293;14202 P000.0264;14202 P000.0289;15371 P000.0291;14321 P000.0277;15395 P000.0297;15395 P003.1157;15784 P000.0267;14333 P000.0284;15533 P000.0268;15533 P000.0285;15848 P000.0269;15639 P000.0279;15861 P000.0292;15861 P000.0298;15920 P000.0271"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1117513) 33554432, degreeTerms% "03746 1;03753 -1;09432 -1;11706 -1;11725 -1;11938 -1;14095 -1;15324 -2;15352 -1;15766 -2;14183 -1;15381 -1;15546 -1;15853 -1;15868 -1;15925 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03753 P003.1158;09432 P000.0256;11706 P000.0257;11725 P000.0258;11938 P000.0259;14095 P000.0260;15324 P000.0290;15352 P000.0296;15766 P000.0263;14183 P000.0264;15324 P003.1159;15381 P000.0297;15766 P003.1160;15546 P000.0268;15853 P000.0269;15868 P000.0292;15925 P000.0271"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1117513) 33554432, degreeTerms% "03746 1;03753 -1;09432 -1;11706 -1;11725 -1;11938 -1;14183 -1;15324 -2;15381 -1;15766 -2;14095 -1;15352 -1;15546 -1;15853 -1;15868 -1;15925 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03753 P003.1158;09432 P000.0256;11706 P000.0257;11725 P000.0258;11938 P000.0259;14095 P000.0260;15324 P000.0290;15352 P000.0296;15766 P000.0263;14183 P000.0264;15324 P003.1159;15381 P000.0297;15766 P003.1160;15546 P000.0268;15853 P000.0269;15868 P000.0292;15925 P000.0271"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2883823) 33554432, degreeTerms% "03746 1;03750 -1;09487 -1;11725 -2;11938 -1;14275 -2;15352 -2;15381 -2;15766 -2;15658 -1;15868 -2;15925 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03750 P000.0272;09487 P000.0273;11725 P000.0258;11725 P003.1161;11938 P000.0259;14275 P000.0275;15352 P000.0296;15381 P003.1156;15766 P000.0263;14275 P003.1162;15381 P000.0297;15352 P003.1157;15766 P003.1160;15658 P000.0279;15868 P000.0292;15868 P003.1163;15925 P000.0271"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-167443) 33554432, degreeTerms% "03746 1;03747 -1;12174 -1;14095 -1;14183 -1;15324 -1;14275 -1;15352 -1;15381 -1;15766 -1;14350 -1;15546 -2;15853 -1;15658 -1;15868 -2;15925 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03747 P003.1158;12174 P000.0282;14095 P000.0260;14183 P000.0283;15324 P000.0290;14275 P000.0275;15352 P000.0296;15381 P003.1156;15766 P000.0263;14350 P000.0284;15546 P000.0268;15546 P003.1164;15853 P000.0269;15658 P000.0279;15868 P000.0292;15868 P003.1163;15925 P000.0271"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03746 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-167443) 33554432, degreeTerms% "03746 1;03747 -1;12174 -1;14183 -1;14095 -1;15324 -1;14275 -1;15381 -1;15352 -1;15766 -1;14350 -1;15546 -2;15853 -1;15658 -1;15868 -2;15925 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03747 P003.1158;12174 P000.0282;14095 P000.0260;14183 P000.0283;15324 P000.0290;14275 P000.0275;15352 P000.0296;15381 P003.1156;15766 P000.0263;14350 P000.0284;15546 P000.0268;15546 P003.1164;15853 P000.0269;15658 P000.0279;15868 P000.0292;15868 P003.1163;15925 P000.0271"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1226247) 33554432, degreeTerms% "03759 1;03763 -1;12235 -1;14399 -1;14419 -3;15699 -3;15738 -3;15887 -3;15911 -1;15929 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03763 P003.1165;12235 P003.1166;14399 P003.1167;14419 P003.1168;15699 P003.1169;14419 P003.1170;15699 P003.1171;15738 P003.1172;15887 P003.1173;14419 P003.1174;15699 P003.1175;15738 P003.1176;15887 P003.1177;15738 P003.1178;15887 P003.1179;15911 P003.1180;15929 P003.1181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1226247) 33554432, degreeTerms% "03759 1;03763 -1;12235 -1;14399 -1;14419 -3;15699 -3;15738 -3;15887 -3;15911 -1;15929 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03763 P003.1165;12235 P003.1166;14399 P003.1167;14419 P003.1168;15699 P003.1169;14419 P003.1170;15699 P003.1171;15738 P003.1172;15887 P003.1173;14419 P003.1174;15699 P003.1175;15738 P003.1176;15887 P003.1177;15738 P003.1178;15887 P003.1179;15911 P003.1180;15929 P003.1181"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-155755) 67108864, degreeTerms% "03759 1;03760 -1;12271 -1;14419 -2;15699 -1;14481 -2;15738 -4;15887 -2;15794 -1;15911 -2;15929 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03760 P003.1182;12271 P003.1183;14419 P003.1168;14419 P003.1184;15699 P003.1169;14481 P003.1185;15738 P003.1172;15738 P003.1186;15887 P003.1173;14481 P003.1187;15738 P003.1176;15738 P003.1188;15887 P003.1177;15794 P003.1189;15911 P003.1180;15911 P003.1190;15929 P003.1181"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-155755) 67108864, degreeTerms% "03759 1;03760 -1;12271 -1;14419 -2;15699 -1;14481 -2;15738 -4;15887 -2;15794 -1;15911 -2;15929 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03760 P003.1182;12271 P003.1183;14419 P003.1168;14419 P003.1184;15699 P003.1169;14481 P003.1185;15738 P003.1172;15738 P003.1186;15887 P003.1173;14481 P003.1187;15738 P003.1176;15738 P003.1188;15887 P003.1177;15794 P003.1189;15911 P003.1180;15911 P003.1190;15929 P003.1181"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03759 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-155755) 67108864, degreeTerms% "03759 1;03760 -1;12271 -1;14419 -2;15699 -1;14481 -2;15738 -4;15887 -2;15794 -1;15911 -2;15929 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03760 P003.1182;12271 P003.1183;14419 P003.1168;14419 P003.1184;15699 P003.1169;14481 P003.1185;15738 P003.1172;15738 P003.1186;15887 P003.1173;14481 P003.1187;15738 P003.1176;15738 P003.1188;15887 P003.1177;15794 P003.1189;15911 P003.1180;15911 P003.1190;15929 P003.1181"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03767 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1391127) 67108864, degreeTerms% "03767 1;03775 -1;12240 -1;14403 -2;15704 -1;14425 -2;15709 -4;15891 -2;15744 -1;15896 -2;15932 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03775 P003.1017;12240 P003.1166;14403 P003.1167;14403 P003.1168;15704 P003.1169;14425 P003.1170;15709 P003.1171;15709 P003.1172;15891 P003.1173;14425 P003.1174;15709 P003.1175;15709 P003.1176;15891 P003.1177;15744 P003.1178;15896 P003.1179;15896 P003.1180;15932 P003.1181"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03767 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-208377) 33554432, degreeTerms% "03767 1;03771 -1;12250 -1;14403 -1;14437 -1;15704 -1;14453 -2;15709 -2;15755 -2;15891 -2;15773 -1;15896 -1;15920 -1;15932 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03771 P003.1191;12250 P003.1192;14403 P003.1167;14437 P003.1184;15704 P003.1169;14453 P003.1193;15709 P003.1171;15755 P003.1186;15891 P003.1173;14453 P003.1194;15709 P003.1175;15755 P003.1188;15891 P003.1177;15773 P003.1195;15896 P003.1179;15920 P003.1190;15932 P003.1181"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-208377) 33554432, degreeTerms% "03767 1;03771 -1;12250 -1;14403 -1;14437 -1;15704 -1;14453 -2;15709 -2;15755 -2;15891 -2;15773 -1;15896 -1;15920 -1;15932 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03767 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-106515) 8388608, degreeTerms% "03767 1;03768 -1;12276 -1;14425 -1;14453 -2;15709 -2;15755 -1;15891 -1;14486 -1;15744 -1;15773 -2;15896 -2;15920 -1;15932 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03768 P003.1070;12276 P003.1196;14425 P003.1170;14453 P003.1193;15709 P003.1171;14453 P003.1185;15709 P003.1172;15755 P003.1186;15891 P003.1173;14486 P003.1197;15744 P003.1178;15773 P003.1195;15896 P003.1179;15773 P003.1189;15896 P003.1180;15920 P003.1190;15932 P003.1181"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-106515) 8388608, degreeTerms% "03767 1;03768 -1;12276 -1;14425 -1;14453 -2;15709 -2;15755 -1;15891 -1;14486 -1;15744 -1;15773 -2;15896 -2;15920 -1;15932 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03779 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-94761) 33554432, degreeTerms% "03779 1;03782 -1;12256 -1;14414 -1;14442 -2;15722 -3;15902 -1;14460 -1;15733 -1;15761 -2;15905 -3;15936 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03782 P003.1198;12256 P003.1166;14414 P003.1167;14442 P003.1168;15722 P003.1169;14442 P003.1170;15722 P003.1171;15722 P003.1199;15902 P003.1173;14460 P003.1174;15733 P003.1175;15761 P003.1176;15905 P003.1177;15761 P003.1178;15905 P003.1179;15905 P003.1200;15936 P003.1181"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-94761) 33554432, degreeTerms% "03779 1;03782 -1;12256 -1;14414 -1;14442 -2;15722 -3;15902 -1;14460 -1;15733 -1;15761 -2;15905 -3;15936 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03779 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-94761) 33554432, degreeTerms% "03779 1;03782 -1;12256 -1;14442 -2;15722 -3;14414 -1;15902 -1;14460 -1;15761 -2;15905 -3;15733 -1;15936 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03782 P003.1198;12256 P003.1166;14414 P003.1167;14442 P003.1168;15722 P003.1169;14442 P003.1170;15722 P003.1171;15722 P003.1199;15902 P003.1173;14460 P003.1174;15733 P003.1175;15761 P003.1176;15905 P003.1177;15761 P003.1178;15905 P003.1179;15905 P003.1200;15936 P003.1181"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-94761) 33554432, degreeTerms% "03779 1;03782 -1;12256 -1;14442 -2;15722 -3;14414 -1;15902 -1;14460 -1;15761 -2;15905 -3;15733 -1;15936 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03779 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1493461) 67108864, degreeTerms% "03779 1;03780 -1;12282 -1;14460 -4;15733 -2;15761 -4;15905 -4;15936 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03780 P003.1017;12282 P003.1201;14460 P003.1174;14460 P003.1194;15733 P003.1175;14460 P003.1202;15761 P003.1176;15761 P003.1188;15905 P003.1177;14460 P003.1203;15761 P003.1178;15761 P003.1195;15905 P003.1179;15733 P003.1189;15905 P003.1200;15905 P003.1204;15936 P003.1181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00004 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1563745) 67108864, degreeTerms% "00004 1;00005 -1;00046 -1;00083 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00005 P001.0469;00046 P001.0470;00083 P001.0443"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00004 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3678219) 67108864, degreeTerms% "00004 1;00009 -1;00026 -1;00083 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00009 P001.0469;00026 P001.0442;00083 P001.0443"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00043 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-813753) 16777216, degreeTerms% "00043 1;00046 -1;00136 -1;00303 -1;00421 -1;00609 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00046 P001.0442;00136 P001.0448;00303 P001.0445;00421 P001.0449;00609 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00043 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (520649) 67108864, degreeTerms% "00043 1;00045 -1;00176 -1;00303 -1;00479 -1;00609 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00045 P001.0442;00176 P001.0583;00303 P001.0445;00479 P001.0582;00609 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00043 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1308921) 33554432, degreeTerms% "00043 1;00044 -1;00249 -1;00421 -1;00479 -1;00609 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00044 P001.0442;00249 P001.0450;00421 P001.0449;00479 P001.0582;00609 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (438167) 33554432, degreeTerms% "00133 1;00136 -1;00736 -1;00891 -1;00956 -2;01540 -2;01635 -1;01790 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00136 P001.0448;00736 P003.1205;00891 P001.0585;00956 P001.0586;01540 P001.0587;00956 P003.1206;01540 P001.0589;01635 P001.0590;01790 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-111399) 8388608, degreeTerms% "00133 1;00135 -1;00764 -1;00891 -1;01292 -2;01540 -2;01709 -1;01790 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00135 P001.0448;00764 P001.0596;00891 P001.0585;01292 P001.0597;01540 P001.0587;01292 P001.0593;01540 P001.0589;01709 P001.0595;01790 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-218849) 8388608, degreeTerms% "00133 1;00134 -1;00822 -1;00956 -1;01292 -1;01540 -1;01387 -1;01635 -1;01709 -1;01790 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00134 P001.0471;00822 P001.0598;00956 P001.0586;01292 P001.0597;01540 P001.0587;01387 P001.0594;01635 P001.0590;01709 P001.0595;01790 P001.0591"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00133 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-218849) 8388608, degreeTerms% "00133 1;00134 -1;00822 -1;00956 -1;01292 -1;01540 -1;01387 -1;01635 -1;01709 -1;01790 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00134 P001.0471;00822 P001.0598;00956 P001.0586;01292 P001.0597;01540 P001.0587;01387 P001.0594;01635 P001.0590;01709 P001.0595;01790 P001.0591"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-544393) 16777216, degreeTerms% "00733 1;00736 -1;03790 -1;03838 -1;03858 -3;04155 -3;04185 -3;04399 -3;04429 -1;04478 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00736 P003.1205;03790 P003.1207;03838 P003.1208;03858 P003.1209;04155 P003.1210;03858 P003.1211;04155 P003.1212;04185 P003.1213;04399 P003.1214;03858 P003.1215;04155 P003.1216;04185 P003.1217;04399 P003.1218;04185 P003.1219;04399 P003.1220;04429 P003.1221;04478 P003.1222"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-85591) 4194304, degreeTerms% "00733 1;00735 -1;03799 -1;03838 -1;04073 -3;04155 -3;04323 -3;04399 -3;04452 -1;04478 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00735 P003.1205;03799 P003.1223;03838 P003.1208;04073 P003.1224;04155 P003.1210;04073 P003.1225;04155 P003.1212;04323 P003.1226;04399 P003.1214;04073 P003.1227;04155 P003.1216;04323 P003.1228;04399 P003.1218;04323 P003.1229;04399 P003.1220;04452 P003.1230;04478 P003.1222"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (167763) 33554432, degreeTerms% "00733 1;00734 -1;03816 -1;03858 -1;04073 -1;04155 -1;04103 -2;04185 -2;04323 -2;04399 -2;04353 -1;04429 -1;04452 -1;04478 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00734 P003.1231;03816 P003.1232;03858 P003.1209;04073 P003.1224;04155 P003.1210;04103 P003.1233;04185 P003.1213;04323 P003.1226;04399 P003.1214;04103 P003.1234;04185 P003.1217;04323 P003.1228;04399 P003.1218;04353 P003.1235;04429 P003.1221;04452 P003.1230;04478 P003.1222"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (167763) 33554432, degreeTerms% "00733 1;00734 -1;03816 -1;03858 -1;04073 -1;04155 -1;04103 -2;04185 -2;04323 -2;04399 -2;04353 -1;04429 -1;04452 -1;04478 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00734 P003.1231;03816 P003.1232;03858 P003.1209;04073 P003.1224;04155 P003.1210;04103 P003.1233;04185 P003.1213;04323 P003.1226;04399 P003.1214;04103 P003.1234;04185 P003.1217;04323 P003.1228;04399 P003.1218;04353 P003.1235;04429 P003.1221;04452 P003.1230;04478 P003.1222"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00733 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (167763) 33554432, degreeTerms% "00733 1;00734 -1;03816 -1;03858 -1;04073 -1;04155 -1;04103 -2;04185 -2;04323 -2;04399 -2;04353 -1;04429 -1;04452 -1;04478 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00734 P003.1231;03816 P003.1232;03858 P003.1209;04073 P003.1224;04155 P003.1210;04103 P003.1233;04185 P003.1213;04323 P003.1226;04399 P003.1214;04103 P003.1234;04185 P003.1217;04323 P003.1228;04399 P003.1218;04353 P003.1235;04429 P003.1221;04452 P003.1230;04478 P003.1222"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-390072518140303128521893317543) 20282409603651670423947251286016, degreeTerms% "03787 1;03790 -1;15939 -1;15948 -1;15952 -4;16005 -4;16010 -6;16079 -6;16084 -4;16121 -4;16126 -1;16136 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03790 P003.1207;15939 P003.1236;15948 P003.1237;15952 P003.1238;16005 P003.1239;15952 P003.1240;16005 P003.1241;16010 P003.1242;16079 P003.1243;15952 P003.1244;16005 P003.1245;16010 P003.1246;16079 P003.1247;16010 P003.1248;16079 P003.1249;16084 P003.1250;16121 P003.1251;15952 P003.1252;16005 P003.1253;16010 P003.1254;16079 P003.1255;16010 P003.1256;16079 P003.1257;16084 P003.1258;16121 P003.1259;16010 P003.1260;16079 P003.1261;16084 P003.1262;16121 P003.1263;16084 P003.1264;16121 P003.1265;16126 P003.1266;16136 P003.1267"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_31_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-977522397979398640006241488997463055) 48576533260022579878717058408018608128, degreeTerms% "03787 1;03789 -1;15941 -1;15948 -1;15991 -4;16005 -4;16065 -6;16079 -6;16108 -4;16121 -4;16130 -1;16136 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03789 P003.1207;15941 P003.1268;15948 P003.1237;15991 P003.1269;16005 P003.1239;15991 P003.1270;16005 P003.1241;16065 P003.1271;16079 P003.1243;15991 P003.1272;16005 P003.1245;16065 P003.1273;16079 P003.1247;16065 P003.1274;16079 P003.1249;16108 P003.1275;16121 P003.1251;15991 P003.1276;16005 P003.1253;16065 P003.1277;16079 P003.1255;16065 P003.1278;16079 P003.1257;16108 P003.1279;16121 P003.1259;16065 P004.1280;16079 P003.1261;16108 P004.1281;16121 P003.1263;16108 P004.1282;16121 P003.1265;16130 P004.1283;16136 P003.1267"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_31_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-130548460412933742270078136371754289) 24288266630011289939358529204009304064, degreeTerms% "03787 1;03788 -1;15944 -1;15952 -1;15991 -1;16005 -1;15996 -3;16010 -3;16065 -3;16079 -3;16070 -3;16084 -3;16108 -3;16121 -3;16113 -1;16126 -1;16130 -1;16136 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03788 P004.1284;15944 P004.1285;15952 P003.1238;15991 P003.1269;16005 P003.1239;15996 P004.1286;16010 P003.1242;16065 P003.1271;16079 P003.1243;15996 P004.1287;16010 P003.1246;16065 P003.1273;16079 P003.1247;16070 P004.1288;16084 P003.1250;16108 P003.1275;16121 P003.1251;15996 P004.1289;16010 P003.1254;16065 P003.1277;16079 P003.1255;16070 P004.1290;16084 P003.1258;16108 P003.1279;16121 P003.1259;16070 P004.1291;16084 P003.1262;16108 P004.1281;16121 P003.1263;16113 P004.1292;16126 P003.1266;16130 P004.1283;16136 P003.1267"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-180353) 33554432, degreeTerms% "03787 1;03788 -1;15944 -1;15952 -1;15991 -1;16005 -1;15996 -3;16010 -3;16065 -3;16079 -3;16070 -3;16084 -3;16108 -3;16121 -3;16113 -1;16126 -1;16130 -1;16136 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03788 P004.1284;15944 P004.1285;15952 P003.1238;15991 P003.1269;16005 P003.1239;15996 P004.1286;16010 P003.1242;16065 P003.1271;16079 P003.1243;15996 P004.1287;16010 P003.1246;16065 P003.1273;16079 P003.1247;16070 P004.1288;16084 P003.1250;16108 P003.1275;16121 P003.1251;15996 P004.1289;16010 P003.1254;16065 P003.1277;16079 P003.1255;16070 P004.1290;16084 P003.1258;16108 P003.1279;16121 P003.1259;16070 P004.1291;16084 P003.1262;16108 P004.1281;16121 P003.1263;16113 P004.1292;16126 P003.1266;16130 P004.1283;16136 P003.1267"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-180353) 33554432, degreeTerms% "03787 1;03788 -1;15944 -1;15952 -1;15991 -1;16005 -1;15996 -3;16010 -3;16065 -3;16079 -3;16070 -3;16084 -3;16108 -3;16121 -3;16113 -1;16126 -1;16130 -1;16136 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03788 P004.1284;15944 P004.1285;15952 P003.1238;15991 P003.1269;16005 P003.1239;15996 P004.1286;16010 P003.1242;16065 P003.1271;16079 P003.1243;15996 P004.1287;16010 P003.1246;16065 P003.1273;16079 P003.1247;16070 P004.1288;16084 P003.1250;16108 P003.1275;16121 P003.1251;15996 P004.1289;16010 P003.1254;16065 P003.1277;16079 P003.1255;16070 P004.1290;16084 P003.1258;16108 P003.1279;16121 P003.1259;16070 P004.1291;16084 P003.1262;16108 P004.1281;16121 P003.1263;16113 P004.1292;16126 P003.1266;16130 P004.1283;16136 P003.1267"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03787 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-180353) 33554432, degreeTerms% "03787 1;03788 -1;15944 -1;15952 -1;15991 -1;16005 -1;15996 -3;16010 -3;16065 -3;16079 -3;16070 -3;16084 -3;16108 -3;16121 -3;16113 -1;16126 -1;16130 -1;16136 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03788 P004.1284;15944 P004.1285;15952 P003.1238;15991 P003.1269;16005 P003.1239;15996 P004.1286;16010 P003.1242;16065 P003.1271;16079 P003.1243;15996 P004.1287;16010 P003.1246;16065 P003.1273;16079 P003.1247;16070 P004.1288;16084 P003.1250;16108 P003.1275;16121 P003.1251;15996 P004.1289;16010 P003.1254;16065 P003.1277;16079 P003.1255;16070 P004.1290;16084 P003.1258;16108 P003.1279;16121 P003.1259;16070 P004.1291;16084 P003.1262;16108 P004.1281;16121 P003.1263;16113 P004.1292;16126 P003.1266;16130 P004.1283;16136 P003.1267"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_31_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00066 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-45981) 33554432, degreeTerms% "00066 1;00068 -1;00160 -1;00362 -2;00633 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00068 P001.0442;00160 P001.0448;00362 P001.0445;00362 P001.0449;00633 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00066 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1397) 16777216, degreeTerms% "00066 1;00067 -1;00214 -1;00362 -1;00512 -1;00633 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00067 P001.0599;00214 P001.0444;00362 P001.0445;00512 P001.0446;00633 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00066 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1397) 16777216, degreeTerms% "00066 1;00067 -1;00214 -1;00362 -1;00512 -1;00633 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00067 P001.0599;00214 P001.0444;00362 P001.0445;00512 P001.0446;00633 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-89691) 2097152, degreeTerms% "00157 1;00160 -1;00748 -1;00924 -2;01556 -1;00968 -1;01577 -2;01806 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00160 P001.0448;00748 P003.1205;00924 P001.0585;00924 P001.0586;01556 P001.0587;00968 P003.1206;01577 P001.0589;01577 P001.0590;01806 P001.0591"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-322955) 16777216, degreeTerms% "00157 1;00159 -1;00785 -1;00924 -1;01308 -1;01556 -1;01329 -1;01577 -1;01725 -1;01806 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00159 P001.0600;00785 P001.0596;00924 P001.0585;01308 P001.0597;01556 P001.0587;01329 P001.0593;01577 P001.0589;01725 P001.0595;01806 P001.0591"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-322955) 16777216, degreeTerms% "00157 1;00159 -1;00785 -1;00924 -1;01308 -1;01556 -1;01329 -1;01577 -1;01725 -1;01806 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00159 P001.0600;00785 P001.0596;00924 P001.0585;01308 P001.0597;01556 P001.0587;01329 P001.0593;01577 P001.0589;01725 P001.0595;01806 P001.0591"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00157 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2803951) 33554432, degreeTerms% "00157 1;00158 -1;00838 -1;00968 -1;01329 -2;01577 -2;01725 -1;01806 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00158 P001.0448;00838 P001.0592;00968 P003.1206;01329 P001.0593;01577 P001.0589;01329 P001.0594;01577 P001.0590;01725 P001.0595;01806 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (90645) 4194304, degreeTerms% "00745 1;00748 -1;03794 -1;03848 -2;04160 -1;03863 -2;04167 -4;04405 -2;04190 -1;04411 -2;04483 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00748 P003.1205;03794 P003.1207;03848 P003.1208;03848 P003.1209;04160 P003.1210;03863 P003.1211;04167 P003.1212;04167 P003.1213;04405 P003.1214;03863 P003.1215;04167 P003.1216;04167 P003.1217;04405 P003.1218;04190 P003.1219;04411 P003.1220;04411 P003.1221;04483 P003.1222"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-149583) 33554432, degreeTerms% "00745 1;00747 -1;03805 -1;03848 -1;04078 -1;04160 -1;04085 -2;04167 -2;04329 -2;04405 -2;04335 -1;04411 -1;04457 -1;04483 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00747 P004.1293;03805 P003.1223;03848 P003.1208;04078 P003.1224;04160 P003.1210;04085 P003.1225;04167 P003.1212;04329 P003.1226;04405 P003.1214;04085 P003.1227;04167 P003.1216;04329 P003.1228;04405 P003.1218;04335 P003.1229;04411 P003.1220;04457 P003.1230;04483 P003.1222"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-149583) 33554432, degreeTerms% "00745 1;00747 -1;03805 -1;03848 -1;04078 -1;04160 -1;04085 -2;04167 -2;04329 -2;04405 -2;04335 -1;04411 -1;04457 -1;04483 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00747 P004.1293;03805 P003.1223;03848 P003.1208;04078 P003.1224;04160 P003.1210;04085 P003.1225;04167 P003.1212;04329 P003.1226;04405 P003.1214;04085 P003.1227;04167 P003.1216;04329 P003.1228;04405 P003.1218;04335 P003.1229;04411 P003.1220;04457 P003.1230;04483 P003.1222"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-930795) 33554432, degreeTerms% "00745 1;00746 -1;03822 -1;03863 -1;04085 -2;04167 -2;04329 -1;04405 -1;04108 -1;04190 -1;04335 -2;04411 -2;04457 -1;04483 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00746 P001.0584;03822 P004.1294;03863 P003.1211;04085 P003.1225;04167 P003.1212;04085 P003.1233;04167 P003.1213;04329 P003.1226;04405 P003.1214;04108 P004.1295;04190 P003.1219;04335 P003.1229;04411 P003.1220;04335 P003.1235;04411 P003.1221;04457 P003.1230;04483 P003.1222"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00745 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-930795) 33554432, degreeTerms% "00745 1;00746 -1;03822 -1;03863 -1;04085 -2;04167 -2;04329 -1;04405 -1;04108 -1;04190 -1;04335 -2;04411 -2;04457 -1;04483 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00746 P001.0584;03822 P004.1294;03863 P003.1211;04085 P003.1225;04167 P003.1212;04085 P003.1233;04167 P003.1213;04329 P003.1226;04405 P003.1214;04108 P004.1295;04190 P003.1219;04335 P003.1229;04411 P003.1220;04335 P003.1235;04411 P003.1221;04457 P003.1230;04483 P003.1222"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-39833289520992077055415130115) 20282409603651670423947251286016, degreeTerms% "03791 1;03794 -1;15940 -1;15950 -2;16006 -1;15953 -3;16007 -6;16080 -3;16011 -3;16081 -6;16122 -3;16085 -1;16123 -2;16137 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03794 P003.1207;15940 P003.1236;15950 P003.1237;15950 P003.1238;16006 P003.1239;15953 P003.1240;16007 P003.1241;16007 P003.1242;16080 P003.1243;15953 P003.1244;16007 P003.1245;16007 P003.1246;16080 P003.1247;16011 P003.1248;16081 P003.1249;16081 P003.1250;16122 P003.1251;15953 P003.1252;16007 P003.1253;16007 P003.1254;16080 P003.1255;16011 P003.1256;16081 P003.1257;16081 P003.1258;16122 P003.1259;16011 P003.1260;16081 P003.1261;16081 P003.1262;16122 P003.1263;16085 P003.1264;16123 P003.1265;16123 P003.1266;16137 P003.1267"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_31_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (212372065365956861511991140857886599) 13856374333745918986868891555570122752, degreeTerms% "03791 1;03793 -1;15942 -1;15950 -1;15992 -1;16006 -1;15993 -3;16007 -3;16066 -3;16080 -3;16067 -3;16081 -3;16109 -3;16122 -3;16110 -1;16123 -1;16131 -1;16137 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03793 P004.1296;15942 P003.1268;15950 P003.1237;15992 P003.1269;16006 P003.1239;15993 P003.1270;16007 P003.1241;16066 P003.1271;16080 P003.1243;15993 P003.1272;16007 P003.1245;16066 P003.1273;16080 P003.1247;16067 P003.1274;16081 P003.1249;16109 P003.1275;16122 P003.1251;15993 P003.1276;16007 P003.1253;16066 P003.1277;16080 P003.1255;16067 P003.1278;16081 P003.1257;16109 P003.1279;16122 P003.1259;16067 P004.1280;16081 P003.1261;16109 P004.1281;16122 P003.1263;16110 P004.1282;16123 P003.1265;16131 P004.1283;16137 P003.1267"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_31_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (257139) 16777216, degreeTerms% "03791 1;03793 -1;15942 -1;15950 -1;15992 -1;16006 -1;15993 -3;16007 -3;16066 -3;16080 -3;16067 -3;16081 -3;16109 -3;16122 -3;16110 -1;16123 -1;16131 -1;16137 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03793 P004.1296;15942 P003.1268;15950 P003.1237;15992 P003.1269;16006 P003.1239;15993 P003.1270;16007 P003.1241;16066 P003.1271;16080 P003.1243;15993 P003.1272;16007 P003.1245;16066 P003.1273;16080 P003.1247;16067 P003.1274;16081 P003.1249;16109 P003.1275;16122 P003.1251;15993 P003.1276;16007 P003.1253;16066 P003.1277;16080 P003.1255;16067 P003.1278;16081 P003.1257;16109 P003.1279;16122 P003.1259;16067 P004.1280;16081 P003.1261;16109 P004.1281;16122 P003.1263;16110 P004.1282;16123 P003.1265;16131 P004.1283;16137 P003.1267"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_31_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32002967400643543121779463321623049) 6928187166872959493434445777785061376, degreeTerms% "03791 1;03792 -1;15945 -1;15953 -1;15993 -2;16007 -2;16066 -1;16080 -1;15997 -2;16011 -2;16067 -4;16081 -4;16109 -2;16122 -2;16071 -1;16085 -1;16110 -2;16123 -2;16131 -1;16137 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03792 P004.1297;15945 P004.1298;15953 P003.1240;15993 P003.1270;16007 P003.1241;15993 P004.1286;16007 P003.1242;16066 P003.1271;16080 P003.1243;15997 P004.1299;16011 P003.1248;16067 P003.1274;16081 P003.1249;16067 P004.1288;16081 P003.1250;16109 P003.1275;16122 P003.1251;15997 P004.1300;16011 P003.1256;16067 P003.1278;16081 P003.1257;16067 P004.1290;16081 P003.1258;16109 P003.1279;16122 P003.1259;16071 P004.1301;16085 P003.1264;16110 P004.1282;16123 P003.1265;16110 P004.1292;16123 P003.1266;16131 P004.1283;16137 P003.1267"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_31_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03791 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-309991) 67108864, degreeTerms% "03791 1;03792 -1;15945 -1;15953 -1;15993 -2;16007 -2;16066 -1;16080 -1;15997 -2;16011 -2;16067 -4;16081 -4;16109 -2;16122 -2;16071 -1;16085 -1;16110 -2;16123 -2;16131 -1;16137 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03792 P004.1297;15945 P004.1298;15953 P003.1240;15993 P003.1270;16007 P003.1241;15993 P004.1286;16007 P003.1242;16066 P003.1271;16080 P003.1243;15997 P004.1299;16011 P003.1248;16067 P003.1274;16081 P003.1249;16067 P004.1288;16081 P003.1250;16109 P003.1275;16122 P003.1251;15997 P004.1300;16011 P003.1256;16067 P003.1278;16081 P003.1257;16067 P004.1290;16081 P003.1258;16109 P003.1279;16122 P003.1259;16071 P004.1301;16085 P003.1264;16110 P004.1282;16123 P003.1265;16110 P004.1292;16123 P003.1266;16131 P004.1283;16137 P003.1267"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_31_3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows01456
end
