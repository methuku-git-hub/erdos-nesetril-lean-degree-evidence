module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import ENReplay.DegreeTransfer.P000
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P018
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03323 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-442071) 16777216, degreeTerms% "03323 1;03330 -1;06849 -1;08153 -1;10780 -2;11630 -2;14089 -1;14414 -1;13227 -1;14548 -1;14941 -2;15282 -2;15559 -1;15733 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03330 P000.0148;06849 P000.0149;08153 P000.0150;10780 P000.0151;11630 P000.0152;10780 P000.0153;11630 P000.0154;14089 P000.0155;14414 P000.0156;13227 P000.0157;14548 P000.0179;14941 P000.0159;15282 P000.0160;14941 P000.0161;15282 P000.0162;15559 P000.0163;15733 P000.0164"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-442071) 16777216, degreeTerms% "03323 1;03330 -1;06849 -1;08153 -1;10780 -2;11630 -2;14089 -1;14414 -1;13227 -1;14548 -1;14941 -2;15282 -2;15559 -1;15733 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03323 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-835315) 33554432, degreeTerms% "03323 1;03326 -1;08982 -1;10780 -2;11630 -1;13407 -1;14089 -2;14414 -1;13920 -1;14941 -2;15282 -1;15451 -1;15559 -2;15733 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03326 P000.0165;08982 P000.0166;10780 P000.0151;10780 P000.0167;11630 P000.0152;13407 P000.0168;14089 P000.0155;14089 P000.0169;14414 P000.0156;13920 P000.0170;14941 P000.0159;14941 P000.0171;15282 P000.0160;15451 P000.0172;15559 P000.0163;15559 P000.0173;15733 P000.0164"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-835315) 33554432, degreeTerms% "03323 1;03326 -1;08982 -1;10780 -2;11630 -1;13407 -1;14089 -2;14414 -1;13920 -1;14941 -2;15282 -1;15451 -1;15559 -2;15733 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03323 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1022067) 67108864, degreeTerms% "03323 1;03324 -1;12096 -1;13227 -2;14548 -1;13920 -2;14941 -4;15282 -2;15451 -1;15559 -2;15733 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03324 P000.0174;12096 P000.0175;13227 P000.0157;13227 P000.0176;14548 P000.0179;13920 P000.0170;14941 P000.0159;14941 P000.0171;15282 P000.0160;13920 P000.0177;14941 P000.0161;14941 P000.0178;15282 P000.0162;15451 P000.0172;15559 P000.0163;15559 P000.0173;15733 P000.0164"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-7167679) 67108864, degreeTerms% "03335 1;03350 -1;06855 -1;08157 -1;10726 -1;11636 -1;10794 -1;11680 -1;14102 -1;14419 -1;13233 -1;14552 -1;14880 -1;15288 -1;15016 -1;15359 -1;15565 -1;15738 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03350 P000.0174;06855 P000.0149;08157 P000.0150;10726 P000.0184;11636 P000.0152;10794 P000.0153;11680 P000.0154;14102 P000.0155;14419 P000.0156;13233 P000.0157;14552 P000.0179;14880 P000.0185;15288 P000.0160;15016 P000.0161;15359 P000.0180;15565 P000.0163;15738 P000.0164"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3456467) 33554432, degreeTerms% "03335 1;03345 -1;06966 -1;08157 -1;10872 -1;11636 -1;10891 -1;11680 -1;14241 -1;14419 -1;13363 -1;14552 -1;15045 -1;15288 -1;15102 -1;15359 -1;15632 -1;15738 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03345 P000.0174;06966 P000.0181;08157 P000.0150;10872 P000.0167;11636 P000.0152;10891 P000.0182;11680 P000.0154;14241 P000.0169;14419 P000.0156;13363 P000.0176;14552 P000.0179;15045 P000.0171;15288 P000.0160;15102 P000.0178;15359 P000.0180;15632 P000.0173;15738 P000.0164"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3242125) 67108864, degreeTerms% "03335 1;03341 -1;08908 -1;10726 -1;10872 -1;11636 -1;13416 -1;14102 -1;14241 -1;14419 -1;13826 -1;14880 -1;15045 -1;15288 -1;15454 -1;15565 -1;15632 -1;15738 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03341 P000.0174;08908 P000.0166;10726 P000.0184;10872 P000.0167;11636 P000.0152;13416 P000.0168;14102 P000.0155;14241 P000.0169;14419 P000.0156;13826 P000.0170;14880 P000.0185;15045 P000.0171;15288 P000.0160;15454 P000.0172;15565 P000.0163;15632 P000.0173;15738 P000.0164"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-96117) 2097152, degreeTerms% "03335 1;03338 -1;09048 -1;10794 -1;10891 -1;11680 -1;13416 -1;14102 -1;14241 -1;14419 -1;14038 -1;15016 -1;15102 -1;15359 -1;15454 -1;15565 -1;15632 -1;15738 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03338 P000.0174;09048 P000.0183;10794 P000.0153;10891 P000.0182;11680 P000.0154;13416 P000.0168;14102 P000.0155;14241 P000.0169;14419 P000.0156;14038 P000.0177;15016 P000.0161;15102 P000.0178;15359 P000.0180;15454 P000.0172;15565 P000.0163;15632 P000.0173;15738 P000.0164"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03335 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2733853) 33554432, degreeTerms% "03335 1;03336 -1;12101 -1;13233 -1;13363 -1;14552 -1;13826 -1;14880 -1;15045 -1;15288 -1;14038 -1;15016 -1;15102 -1;15359 -1;15454 -1;15565 -1;15632 -1;15738 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03336 P000.0174;12101 P000.0175;13233 P000.0157;13363 P000.0176;14552 P000.0179;13826 P000.0170;14880 P000.0185;15045 P000.0171;15288 P000.0160;14038 P000.0177;15016 P000.0161;15102 P000.0178;15359 P000.0180;15454 P000.0172;15565 P000.0163;15632 P000.0173;15738 P000.0164"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2958427) 67108864, degreeTerms% "03356 1;03367 -1;06862 -1;08163 -1;10738 -2;11642 -2;14109 -1;14425 -1;13240 -1;14563 -1;14906 -2;15307 -2;15571 -1;15744 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03367 P000.0174;06862 P000.0149;08163 P000.0150;10738 P000.0184;11642 P000.0152;10738 P000.0186;11642 P000.0154;14109 P000.0155;14425 P000.0156;13240 P000.0157;14563 P000.0179;14906 P000.0185;15307 P000.0160;14906 P000.0187;15307 P000.0162;15571 P000.0163;15744 P000.0164"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2048571) 33554432, degreeTerms% "03356 1;03363 -1;06973 -1;08163 -1;10877 -2;11642 -2;14248 -1;14425 -1;13370 -1;14563 -1;15057 -2;15307 -2;15639 -1;15744 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03363 P000.0174;06973 P000.0181;08163 P000.0150;10877 P000.0167;11642 P000.0152;10877 P000.0182;11642 P000.0154;14248 P000.0169;14425 P000.0156;13370 P000.0176;14563 P000.0179;15057 P000.0171;15307 P000.0160;15057 P000.0178;15307 P000.0162;15639 P000.0173;15744 P000.0164"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (99913) 8388608, degreeTerms% "03356 1;03359 -1;08942 -1;10738 -1;10877 -1;11642 -1;13420 -1;14109 -1;14248 -1;14425 -1;13881 -1;14906 -1;15057 -1;15307 -1;15458 -1;15571 -1;15639 -1;15744 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03359 P000.0165;08942 P000.0166;10738 P000.0184;10877 P000.0167;11642 P000.0152;13420 P000.0168;14109 P000.0155;14248 P000.0169;14425 P000.0156;13881 P000.0170;14906 P000.0185;15057 P000.0171;15307 P000.0160;15458 P000.0172;15571 P000.0163;15639 P000.0173;15744 P000.0164"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (99913) 8388608, degreeTerms% "03356 1;03359 -1;08942 -1;10738 -1;10877 -1;11642 -1;13420 -1;14109 -1;14248 -1;14425 -1;13881 -1;14906 -1;15057 -1;15307 -1;15458 -1;15571 -1;15639 -1;15744 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03356 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3964781) 67108864, degreeTerms% "03356 1;03357 -1;12108 -1;13240 -1;13370 -1;14563 -1;13881 -2;14906 -2;15057 -2;15307 -2;15458 -1;15571 -1;15639 -1;15744 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03357 P000.0174;12108 P000.0175;13240 P000.0157;13370 P000.0176;14563 P000.0179;13881 P000.0170;14906 P000.0185;15057 P000.0171;15307 P000.0160;13881 P000.0177;14906 P000.0187;15057 P000.0178;15307 P000.0162;15458 P000.0172;15571 P000.0163;15639 P000.0173;15744 P000.0164"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3897729) 67108864, degreeTerms% "03372 1;03387 -1;06868 -1;08168 -1;10745 -1;11649 -1;10799 -1;11693 -1;14122 -1;14431 -1;13151 -1;14558 -1;14892 -1;15300 -1;14967 -1;15366 -1;15576 -1;15749 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03387 P000.0174;06868 P000.0149;08168 P000.0150;10745 P000.0184;11649 P000.0152;10799 P000.0186;11693 P000.0154;14122 P000.0155;14431 P000.0156;13151 P000.0157;14558 P000.0158;14892 P000.0185;15300 P000.0160;14967 P000.0187;15366 P000.0162;15576 P000.0163;15749 P000.0164"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4170709) 67108864, degreeTerms% "03372 1;03382 -1;06979 -1;08168 -1;10884 -1;11649 -1;10898 -1;11693 -1;14254 -1;14431 -1;13331 -1;14558 -1;15050 -1;15300 -1;15076 -1;15366 -1;15645 -1;15749 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03382 P000.0174;06979 P000.0181;08168 P000.0150;10884 P000.0167;11649 P000.0152;10898 P000.0182;11693 P000.0154;14254 P000.0169;14431 P000.0156;13331 P000.0176;14558 P000.0158;15050 P000.0171;15300 P000.0160;15076 P000.0178;15366 P000.0162;15645 P000.0173;15749 P000.0164"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3988321) 67108864, degreeTerms% "03372 1;03378 -1;08949 -1;10745 -1;10884 -1;11649 -1;13426 -1;14122 -1;14254 -1;14431 -1;13853 -1;14892 -1;15050 -1;15300 -1;15464 -1;15576 -1;15645 -1;15749 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03378 P000.0174;08949 P000.0166;10745 P000.0184;10884 P000.0167;11649 P000.0152;13426 P000.0168;14122 P000.0155;14254 P000.0169;14431 P000.0156;13853 P000.0170;14892 P000.0185;15050 P000.0171;15300 P000.0160;15464 P000.0172;15576 P000.0163;15645 P000.0173;15749 P000.0164"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1159761) 16777216, degreeTerms% "03372 1;03375 -1;09055 -1;10799 -1;10898 -1;11693 -1;13426 -1;14122 -1;14254 -1;14431 -1;13992 -1;14967 -1;15076 -1;15366 -1;15464 -1;15576 -1;15645 -1;15749 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03375 P000.0174;09055 P000.0183;10799 P000.0186;10898 P000.0182;11693 P000.0154;13426 P000.0168;14122 P000.0155;14254 P000.0169;14431 P000.0156;13992 P000.0177;14967 P000.0187;15076 P000.0178;15366 P000.0162;15464 P000.0172;15576 P000.0163;15645 P000.0173;15749 P000.0164"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03372 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3190359) 67108864, degreeTerms% "03372 1;03373 -1;12042 -1;13151 -1;13331 -1;14558 -1;13853 -1;14892 -1;15050 -1;15300 -1;13992 -1;14967 -1;15076 -1;15366 -1;15464 -1;15576 -1;15645 -1;15749 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03373 P000.0174;12042 P000.0175;13151 P000.0157;13331 P000.0176;14558 P000.0158;13853 P000.0170;14892 P000.0185;15050 P000.0171;15300 P000.0160;13992 P000.0177;14967 P000.0187;15076 P000.0178;15366 P000.0162;15464 P000.0172;15576 P000.0163;15645 P000.0173;15749 P000.0164"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-465163) 16777216, degreeTerms% "03393 1;03403 -1;06882 -1;08175 -1;10759 -1;11655 -1;10811 -1;11700 -1;14129 -1;14437 -1;13267 -1;14568 -1;14913 -1;15314 -1;15033 -1;15371 -1;15582 -1;15755 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03403 P000.0148;06882 P000.0149;08175 P000.0150;10759 P000.0184;11655 P000.0152;10811 P000.0153;11700 P000.0154;14129 P000.0155;14437 P000.0156;13267 P000.0157;14568 P000.0179;14913 P000.0185;15314 P000.0160;15033 P000.0161;15371 P000.0180;15582 P000.0163;15755 P000.0164"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-465163) 16777216, degreeTerms% "03393 1;03403 -1;06882 -1;08175 -1;10759 -1;11655 -1;10811 -1;11700 -1;14129 -1;14437 -1;13267 -1;14568 -1;14913 -1;15314 -1;15033 -1;15371 -1;15582 -1;15755 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2306427) 67108864, degreeTerms% "03393 1;03399 -1;08915 -1;10759 -2;11655 -1;13420 -1;14129 -2;14437 -1;13833 -1;14913 -2;15314 -1;15458 -1;15582 -2;15755 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03399 P000.0174;08915 P000.0166;10759 P000.0184;10759 P000.0188;11655 P000.0152;13420 P000.0189;14129 P000.0155;14129 P000.0169;14437 P000.0156;13833 P000.0170;14913 P000.0185;14913 P000.0190;15314 P000.0160;15458 P000.0191;15582 P000.0163;15582 P000.0173;15755 P000.0164"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-872721) 33554432, degreeTerms% "03393 1;03396 -1;09062 -1;10811 -2;11700 -1;13420 -1;14129 -2;14437 -1;14045 -1;15033 -2;15371 -1;15458 -1;15582 -2;15755 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03396 P000.0174;09062 P000.0183;10811 P000.0153;10811 P000.0182;11700 P000.0154;13420 P000.0189;14129 P000.0155;14129 P000.0169;14437 P000.0156;14045 P000.0177;15033 P000.0161;15033 P000.0178;15371 P000.0180;15458 P000.0191;15582 P000.0163;15582 P000.0173;15755 P000.0164"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03393 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2944491) 67108864, degreeTerms% "03393 1;03394 -1;12114 -1;13267 -2;14568 -1;13833 -1;14913 -2;15314 -1;14045 -1;15033 -2;15371 -1;15458 -1;15582 -2;15755 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03394 P000.0174;12114 P000.0175;13267 P000.0157;13267 P000.0176;14568 P000.0179;13833 P000.0170;14913 P000.0185;14913 P000.0190;15314 P000.0160;14045 P000.0177;15033 P000.0161;15033 P000.0178;15371 P000.0180;15458 P000.0191;15582 P000.0163;15582 P000.0173;15755 P000.0164"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3122779) 33554432, degreeTerms% "03409 1;03416 -1;06889 -1;08180 -1;10780 -1;11660 -2;10806 -1;14136 -1;14442 -1;13274 -1;14577 -1;14941 -1;15331 -2;15021 -1;15589 -1;15761 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03416 P000.0192;06889 P000.0149;08180 P000.0150;10780 P000.0184;11660 P000.0152;10806 P000.0153;11660 P000.0193;14136 P000.0155;14442 P000.0156;13274 P000.0157;14577 P000.0179;14941 P000.0185;15331 P000.0160;15021 P000.0161;15331 P000.0194;15589 P000.0163;15761 P000.0164"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3122779) 33554432, degreeTerms% "03409 1;03416 -1;06889 -1;08180 -1;10806 -1;11660 -2;10780 -1;14136 -1;14442 -1;13274 -1;14577 -1;15021 -1;15331 -2;14941 -1;15589 -1;15761 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03416 P000.0192;06889 P000.0149;08180 P000.0150;10780 P000.0184;11660 P000.0152;10806 P000.0153;11660 P000.0193;14136 P000.0155;14442 P000.0156;13274 P000.0157;14577 P000.0179;14941 P000.0185;15331 P000.0160;15021 P000.0161;15331 P000.0194;15589 P000.0163;15761 P000.0164"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3803563) 67108864, degreeTerms% "03409 1;03412 -1;08956 -1;10780 -1;10806 -1;11660 -1;13433 -1;14136 -2;14442 -1;13888 -1;14941 -1;15021 -1;15331 -1;15471 -1;15589 -2;15761 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03412 P000.0192;08956 P000.0166;10780 P000.0184;10806 P000.0167;11660 P000.0152;13433 P000.0168;14136 P000.0155;14136 P000.0195;14442 P000.0156;13888 P000.0170;14941 P000.0185;15021 P000.0171;15331 P000.0160;15471 P000.0172;15589 P000.0163;15589 P000.0196;15761 P000.0164"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3803563) 67108864, degreeTerms% "03409 1;03412 -1;08956 -1;10806 -1;10780 -1;11660 -1;13433 -1;14136 -2;14442 -1;13888 -1;15021 -1;14941 -1;15331 -1;15471 -1;15589 -2;15761 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03412 P000.0192;08956 P000.0166;10780 P000.0184;10806 P000.0167;11660 P000.0152;13433 P000.0168;14136 P000.0155;14136 P000.0195;14442 P000.0156;13888 P000.0170;14941 P000.0185;15021 P000.0171;15331 P000.0160;15471 P000.0172;15589 P000.0163;15589 P000.0196;15761 P000.0164"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03409 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-9031433) 33554432, degreeTerms% "03409 1;03410 -1;12120 -1;13274 -2;14577 -1;13888 -2;14941 -2;15021 -2;15331 -2;15471 -1;15589 -2;15761 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03410 P000.0174;12120 P000.0175;13274 P000.0157;13274 P000.0197;14577 P000.0179;13888 P000.0170;14941 P000.0185;15021 P000.0171;15331 P000.0160;13888 P000.0198;15021 P000.0161;14941 P000.0199;15331 P000.0194;15471 P000.0172;15589 P000.0163;15589 P000.0196;15761 P000.0164"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-257013) 8388608, degreeTerms% "03422 1;03437 -1;06896 -1;08184 -1;10787 -1;11667 -1;10818 -1;11711 -1;14143 -1;14447 -1;13253 -1;14573 -1;14934 -1;15324 -1;15026 -1;15377 -1;15596 -1;15766 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03437 P000.0174;06896 P000.0149;08184 P000.0150;10787 P000.0184;11667 P000.0152;10818 P000.0153;11711 P000.0154;14143 P000.0155;14447 P000.0156;13253 P000.0157;14573 P000.0179;14934 P000.0185;15324 P000.0160;15026 P000.0161;15377 P000.0180;15596 P000.0163;15766 P000.0164"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2488673) 33554432, degreeTerms% "03422 1;03432 -1;06922 -1;08184 -1;10837 -1;11667 -1;10858 -1;11711 -1;14215 -1;14447 -1;13176 -1;14573 -1;14974 -1;15324 -1;15002 -1;15377 -1;15614 -1;15766 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03432 P000.0174;06922 P000.0181;08184 P000.0150;10837 P000.0188;11667 P000.0152;10858 P000.0200;11711 P000.0154;14215 P000.0169;14447 P000.0156;13176 P000.0176;14573 P000.0179;14974 P000.0190;15324 P000.0160;15002 P000.0199;15377 P000.0180;15614 P000.0173;15766 P000.0164"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-175943) 8388608, degreeTerms% "03422 1;03428 -1;08963 -1;10787 -1;10837 -1;11667 -1;13436 -1;14143 -1;14215 -1;14447 -1;13860 -1;14934 -1;14974 -1;15324 -1;15474 -1;15596 -1;15614 -1;15766 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03428 P000.0174;08963 P000.0166;10787 P000.0184;10837 P000.0188;11667 P000.0152;13436 P000.0168;14143 P000.0155;14215 P000.0169;14447 P000.0156;13860 P000.0170;14934 P000.0185;14974 P000.0190;15324 P000.0160;15474 P000.0172;15596 P000.0163;15614 P000.0173;15766 P000.0164"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5981929) 67108864, degreeTerms% "03422 1;03425 -1;09068 -1;10818 -1;10858 -1;11711 -1;13436 -1;14143 -1;14215 -1;14447 -1;13999 -1;15026 -1;15002 -1;15377 -1;15474 -1;15596 -1;15614 -1;15766 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03425 P000.0174;09068 P000.0183;10818 P000.0153;10858 P000.0200;11711 P000.0154;13436 P000.0168;14143 P000.0155;14215 P000.0169;14447 P000.0156;13999 P000.0198;15026 P000.0161;15002 P000.0199;15377 P000.0180;15474 P000.0172;15596 P000.0163;15614 P000.0173;15766 P000.0164"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03422 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3507231) 67108864, degreeTerms% "03422 1;03423 -1;12049 -1;13253 -1;13176 -1;14573 -1;13860 -1;14934 -1;14974 -1;15324 -1;13999 -1;15026 -1;15002 -1;15377 -1;15474 -1;15596 -1;15614 -1;15766 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03423 P000.0174;12049 P000.0201;13253 P000.0157;13176 P000.0176;14573 P000.0179;13860 P000.0170;14934 P000.0185;14974 P000.0190;15324 P000.0160;13999 P000.0198;15026 P000.0161;15002 P000.0199;15377 P000.0180;15474 P000.0172;15596 P000.0163;15614 P000.0173;15766 P000.0164"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3050757) 67108864, degreeTerms% "03443 1;03458 -1;06903 -1;08191 -1;10766 -1;11673 -1;10811 -1;11718 -1;14150 -1;14453 -1;13281 -1;14581 -1;14927 -1;15345 -1;15033 -1;15395 -1;15603 -1;15773 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03458 P000.0174;06903 P000.0149;08191 P000.0150;10766 P000.0184;11673 P000.0152;10811 P000.0186;11718 P000.0154;14150 P000.0155;14453 P000.0156;13281 P000.0157;14581 P000.0179;14927 P000.0185;15345 P000.0160;15033 P000.0187;15395 P000.0180;15603 P000.0163;15773 P000.0164"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3991463) 67108864, degreeTerms% "03443 1;03453 -1;06986 -1;08191 -1;10877 -1;11673 -1;10905 -1;11718 -1;14261 -1;14453 -1;13376 -1;14581 -1;15057 -1;15345 -1;15109 -1;15395 -1;15670 -1;15773 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03453 P000.0174;06986 P000.0181;08191 P000.0150;10877 P000.0188;11673 P000.0152;10905 P000.0182;11718 P000.0154;14261 P000.0169;14453 P000.0156;13376 P000.0176;14581 P000.0179;15057 P000.0190;15345 P000.0160;15109 P000.0178;15395 P000.0180;15670 P000.0173;15773 P000.0164"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1033787) 33554432, degreeTerms% "03443 1;03449 -1;08921 -1;10766 -1;10877 -1;11673 -1;13394 -1;14150 -1;14261 -1;14453 -1;13839 -1;14927 -1;15057 -1;15345 -1;15427 -1;15603 -1;15670 -1;15773 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03449 P000.0174;08921 P000.0166;10766 P000.0184;10877 P000.0188;11673 P000.0152;13394 P000.0189;14150 P000.0155;14261 P000.0169;14453 P000.0156;13839 P000.0170;14927 P000.0185;15057 P000.0190;15345 P000.0160;15427 P000.0191;15603 P000.0163;15670 P000.0173;15773 P000.0164"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2395031) 67108864, degreeTerms% "03443 1;03446 -1;08988 -1;10811 -1;10905 -1;11718 -1;13394 -1;14150 -1;14261 -1;14453 -1;13926 -1;15033 -1;15109 -1;15395 -1;15427 -1;15603 -1;15670 -1;15773 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03446 P000.0174;08988 P000.0183;10811 P000.0186;10905 P000.0182;11718 P000.0154;13394 P000.0189;14150 P000.0155;14261 P000.0169;14453 P000.0156;13926 P000.0177;15033 P000.0187;15109 P000.0178;15395 P000.0180;15427 P000.0191;15603 P000.0163;15670 P000.0173;15773 P000.0164"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03443 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3409035) 67108864, degreeTerms% "03443 1;03444 -1;12125 -1;13281 -1;13376 -1;14581 -1;13839 -1;14927 -1;15057 -1;15345 -1;13926 -1;15033 -1;15109 -1;15395 -1;15427 -1;15603 -1;15670 -1;15773 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03444 P000.0174;12125 P000.0175;13281 P000.0157;13376 P000.0176;14581 P000.0179;13839 P000.0170;14927 P000.0185;15057 P000.0190;15345 P000.0160;13926 P000.0177;15033 P000.0187;15109 P000.0178;15395 P000.0180;15427 P000.0191;15603 P000.0163;15670 P000.0173;15773 P000.0164"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-112573) 4194304, degreeTerms% "03464 1;03475 -1;06910 -1;08197 -1;10825 -2;11732 -2;14209 -1;14466 -1;13139 -1;14552 -1;14955 -2;15359 -2;15609 -1;15779 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03475 P000.0174;06910 P000.0149;08197 P000.0150;10825 P000.0184;11732 P000.0152;10825 P000.0186;11732 P000.0154;14209 P000.0155;14466 P000.0156;13139 P000.0157;14552 P000.0158;14955 P000.0185;15359 P000.0160;14955 P000.0187;15359 P000.0162;15609 P000.0163;15779 P000.0164"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-576731) 67108864, degreeTerms% "03464 1;03471 -1;06993 -1;08197 -1;10917 -2;11732 -2;14282 -1;14466 -1;13319 -1;14552 -1;15069 -2;15359 -2;15677 -1;15779 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03471 P000.0174;06993 P000.0181;08197 P000.0150;10917 P000.0167;11732 P000.0152;10917 P000.0182;11732 P000.0154;14282 P000.0169;14466 P000.0156;13319 P000.0176;14552 P000.0158;15069 P000.0171;15359 P000.0160;15069 P000.0178;15359 P000.0162;15677 P000.0173;15779 P000.0164"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (526301) 33554432, degreeTerms% "03464 1;03467 -1;09075 -1;10825 -1;10917 -1;11732 -1;13443 -1;14209 -1;14282 -1;14466 -1;13965 -1;14955 -1;15069 -1;15359 -1;15485 -1;15609 -1;15677 -1;15779 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03467 P000.0165;09075 P000.0166;10825 P000.0184;10917 P000.0167;11732 P000.0152;13443 P000.0168;14209 P000.0155;14282 P000.0169;14466 P000.0156;13965 P000.0170;14955 P000.0185;15069 P000.0171;15359 P000.0160;15485 P000.0172;15609 P000.0163;15677 P000.0173;15779 P000.0164"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (526301) 33554432, degreeTerms% "03464 1;03467 -1;09075 -1;10825 -1;10917 -1;11732 -1;13443 -1;14209 -1;14282 -1;14466 -1;13965 -1;14955 -1;15069 -1;15359 -1;15485 -1;15609 -1;15677 -1;15779 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03464 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2131383) 67108864, degreeTerms% "03464 1;03465 -1;12019 -1;13139 -1;13319 -1;14552 -1;13965 -2;14955 -2;15069 -2;15359 -2;15485 -1;15609 -1;15677 -1;15779 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03465 P000.0174;12019 P000.0175;13139 P000.0157;13319 P000.0176;14552 P000.0158;13965 P000.0170;14955 P000.0185;15069 P000.0171;15359 P000.0160;13965 P000.0177;14955 P000.0187;15069 P000.0178;15359 P000.0162;15485 P000.0172;15609 P000.0163;15677 P000.0173;15779 P000.0164"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-610367) 33554432, degreeTerms% "03480 1;03487 -1;06929 -1;08208 -1;10865 -2;11738 -2;14222 -1;14471 -1;13164 -1;14568 -1;14995 -2;15371 -2;15621 -1;15784 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03487 P000.0148;06929 P000.0149;08208 P000.0150;10865 P000.0184;11738 P000.0152;10865 P000.0186;11738 P000.0154;14222 P000.0155;14471 P000.0156;13164 P000.0157;14568 P000.0158;14995 P000.0185;15371 P000.0160;14995 P000.0187;15371 P000.0162;15621 P000.0163;15784 P000.0164"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-610367) 33554432, degreeTerms% "03480 1;03487 -1;06929 -1;08208 -1;10865 -2;11738 -2;14222 -1;14471 -1;13164 -1;14568 -1;14995 -2;15371 -2;15621 -1;15784 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-924015) 16777216, degreeTerms% "03480 1;03483 -1;09082 -1;10865 -2;11738 -1;13449 -1;14222 -2;14471 -1;13972 -1;14995 -2;15371 -1;15491 -1;15621 -2;15784 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03483 P000.0165;09082 P000.0166;10865 P000.0184;10865 P000.0188;11738 P000.0152;13449 P000.0168;14222 P000.0155;14222 P000.0169;14471 P000.0156;13972 P000.0170;14995 P000.0185;14995 P000.0190;15371 P000.0160;15491 P000.0172;15621 P000.0163;15621 P000.0173;15784 P000.0164"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-924015) 16777216, degreeTerms% "03480 1;03483 -1;09082 -1;10865 -2;11738 -1;13449 -1;14222 -2;14471 -1;13972 -1;14995 -2;15371 -1;15491 -1;15621 -2;15784 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03483 P000.0165;09082 P000.0166;10865 P000.0184;10865 P000.0188;11738 P000.0152;13449 P000.0168;14222 P000.0155;14222 P000.0169;14471 P000.0156;13972 P000.0170;14995 P000.0185;14995 P000.0190;15371 P000.0160;15491 P000.0172;15621 P000.0163;15621 P000.0173;15784 P000.0164"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03480 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3636755) 67108864, degreeTerms% "03480 1;03481 -1;12025 -1;13164 -2;14568 -1;13972 -2;14995 -4;15371 -2;15491 -1;15621 -2;15784 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03481 P000.0174;12025 P000.0175;13164 P000.0157;13164 P000.0176;14568 P000.0158;13972 P000.0170;14995 P000.0185;14995 P000.0190;15371 P000.0160;13972 P000.0177;14995 P000.0187;14995 P000.0199;15371 P000.0162;15491 P000.0172;15621 P000.0163;15621 P000.0173;15784 P000.0164"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-36847) 524288, degreeTerms% "03492 1;03503 -1;06935 -1;08217 -1;10844 -2;11743 -2;14228 -1;14475 -1;13183 -1;14587 -1;14988 -2;15388 -2;15627 -1;15789 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03503 P000.0174;06935 P000.0149;08217 P000.0150;10844 P000.0184;11743 P000.0152;10844 P000.0186;11743 P000.0154;14228 P000.0155;14475 P000.0156;13183 P000.0157;14587 P000.0158;14988 P000.0185;15388 P000.0160;14988 P000.0187;15388 P000.0162;15627 P000.0163;15789 P000.0164"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-7513117) 67108864, degreeTerms% "03492 1;03499 -1;06999 -1;08217 -1;10910 -2;11743 -2;14288 -1;14475 -1;13338 -1;14587 -1;15088 -2;15388 -2;15688 -1;15789 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03499 P000.0174;06999 P000.0181;08217 P000.0150;10910 P000.0188;11743 P000.0152;10910 P000.0200;11743 P000.0154;14288 P000.0169;14475 P000.0156;13338 P000.0176;14587 P000.0158;15088 P000.0171;15388 P000.0160;15088 P000.0178;15388 P000.0162;15688 P000.0173;15789 P000.0164"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-550353) 16777216, degreeTerms% "03492 1;03495 -1;08995 -1;10844 -1;10910 -1;11743 -1;13410 -1;14228 -1;14288 -1;14475 -1;13907 -1;14988 -1;15088 -1;15388 -1;15440 -1;15627 -1;15688 -1;15789 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03495 P000.0165;08995 P000.0166;10844 P000.0184;10910 P000.0188;11743 P000.0152;13410 P000.0189;14228 P000.0155;14288 P000.0169;14475 P000.0156;13907 P000.0170;14988 P000.0185;15088 P000.0171;15388 P000.0160;15440 P000.0191;15627 P000.0163;15688 P000.0173;15789 P000.0164"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-550353) 16777216, degreeTerms% "03492 1;03495 -1;08995 -1;10844 -1;10910 -1;11743 -1;13410 -1;14228 -1;14288 -1;14475 -1;13907 -1;14988 -1;15088 -1;15388 -1;15440 -1;15627 -1;15688 -1;15789 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03495 P000.0165;08995 P000.0166;10844 P000.0184;10910 P000.0188;11743 P000.0152;13410 P000.0189;14228 P000.0155;14288 P000.0169;14475 P000.0156;13907 P000.0170;14988 P000.0185;15088 P000.0171;15388 P000.0160;15440 P000.0191;15627 P000.0163;15688 P000.0173;15789 P000.0164"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03492 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2145877) 67108864, degreeTerms% "03492 1;03493 -1;12056 -1;13183 -1;13338 -1;14587 -1;13907 -2;14988 -2;15088 -2;15388 -2;15440 -1;15627 -1;15688 -1;15789 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03493 P000.0174;12056 P000.0175;13183 P000.0157;13338 P000.0176;14587 P000.0158;13907 P000.0170;14988 P000.0185;15088 P000.0171;15388 P000.0160;13907 P000.0177;14988 P000.0187;15088 P000.0178;15388 P000.0162;15440 P000.0191;15627 P000.0163;15688 P000.0173;15789 P000.0164"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-410849) 8388608, degreeTerms% "03508 1;03515 -1;07005 -1;08223 -1;10891 -2;11750 -2;14301 -1;14481 -1;13383 -1;14593 -1;15102 -2;15412 -2;15694 -1;15794 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03515 P000.0148;07005 P000.0149;08223 P000.0150;10891 P000.0184;11750 P000.0152;10891 P000.0186;11750 P000.0154;14301 P000.0155;14481 P000.0156;13383 P000.0157;14593 P000.0179;15102 P000.0185;15412 P000.0160;15102 P000.0187;15412 P000.0162;15694 P000.0163;15794 P000.0164"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-410849) 8388608, degreeTerms% "03508 1;03515 -1;07005 -1;08223 -1;10891 -2;11750 -2;14301 -1;14481 -1;13383 -1;14593 -1;15102 -2;15412 -2;15694 -1;15794 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03515 P000.0148;07005 P000.0149;08223 P000.0150;10891 P000.0184;11750 P000.0152;10891 P000.0186;11750 P000.0154;14301 P000.0155;14481 P000.0156;13383 P000.0157;14593 P000.0179;15102 P000.0185;15412 P000.0160;15102 P000.0187;15412 P000.0162;15694 P000.0163;15794 P000.0164"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-650249) 33554432, degreeTerms% "03508 1;03511 -1;08970 -1;10891 -2;11750 -1;13389 -1;14301 -2;14481 -1;13895 -1;15102 -2;15412 -1;15422 -1;15694 -2;15794 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03511 P000.0165;08970 P000.0166;10891 P000.0184;10891 P000.0188;11750 P000.0152;13389 P000.0189;14301 P000.0155;14301 P000.0169;14481 P000.0156;13895 P000.0170;15102 P000.0185;15102 P000.0190;15412 P000.0160;15422 P000.0191;15694 P000.0163;15694 P000.0173;15794 P000.0164"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-650249) 33554432, degreeTerms% "03508 1;03511 -1;08970 -1;10891 -2;11750 -1;13389 -1;14301 -2;14481 -1;13895 -1;15102 -2;15412 -1;15422 -1;15694 -2;15794 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03511 P000.0165;08970 P000.0166;10891 P000.0184;10891 P000.0188;11750 P000.0152;13389 P000.0189;14301 P000.0155;14301 P000.0169;14481 P000.0156;13895 P000.0170;15102 P000.0185;15102 P000.0190;15412 P000.0160;15422 P000.0191;15694 P000.0163;15694 P000.0173;15794 P000.0164"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03508 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1972825) 67108864, degreeTerms% "03508 1;03509 -1;12132 -1;13383 -2;14593 -1;13895 -2;15102 -4;15412 -2;15422 -1;15694 -2;15794 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03509 P000.0174;12132 P000.0175;13383 P000.0157;13383 P000.0176;14593 P000.0179;13895 P000.0170;15102 P000.0185;15102 P000.0190;15412 P000.0160;13895 P000.0177;15102 P000.0187;15102 P000.0199;15412 P000.0162;15422 P000.0191;15694 P000.0163;15694 P000.0173;15794 P000.0164"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-106009) 67108864, degreeTerms% "03520 1;03531 -1;08478 -1;11256 -1;11301 -1;11832 -1;11340 -2;14880 -2;14955 -2;15509 -2;11859 -1;15565 -1;15609 -1;15832 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03531 P000.0202;08478 P000.0203;11256 P000.0204;11301 P000.0205;11832 P000.0206;11340 P000.0207;14880 P000.0208;14955 P000.0209;15509 P000.0210;11340 P000.0211;14880 P000.0212;14955 P000.0213;15509 P000.0214;11859 P000.0215;15565 P000.0216;15609 P000.0217;15832 P000.0218"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1038617) 67108864, degreeTerms% "03520 1;03527 -1;09178 -1;11256 -1;11481 -1;11832 -1;13661 -2;14880 -2;15126 -2;15509 -2;15240 -1;15565 -1;15798 -1;15832 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03527 P000.0202;09178 P000.0219;11256 P000.0204;11481 P000.0220;11832 P000.0206;13661 P000.0221;14880 P000.0208;15126 P000.0222;15509 P000.0210;13661 P000.0223;14880 P000.0212;15126 P000.0224;15509 P000.0214;15240 P000.0225;15565 P000.0216;15798 P000.0226;15832 P000.0218"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-178119) 67108864, degreeTerms% "03520 1;03524 -1;09298 -1;11301 -1;11481 -1;11832 -1;13802 -2;14955 -2;15126 -2;15509 -2;15250 -1;15609 -1;15798 -1;15832 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03524 P000.0202;09298 P000.0227;11301 P000.0205;11481 P000.0220;11832 P000.0206;13802 P000.0228;14955 P000.0209;15126 P000.0222;15509 P000.0210;13802 P000.0229;14955 P000.0213;15126 P000.0224;15509 P000.0214;15250 P000.0230;15609 P000.0217;15798 P000.0226;15832 P000.0218"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03520 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-184209) 8388608, degreeTerms% "03520 1;03521 -1;09318 -1;11340 -1;13661 -1;14880 -1;13802 -1;14955 -1;15126 -1;15509 -1;11595 -1;11859 -1;15240 -1;15565 -1;15250 -1;15609 -1;15798 -1;15832 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03521 P000.0231;09318 P000.0232;11340 P000.0207;13661 P000.0221;14880 P000.0208;13802 P000.0228;14955 P000.0209;15126 P000.0222;15509 P000.0210;11595 P000.0233;11859 P000.0215;15240 P000.0225;15565 P000.0216;15250 P000.0230;15609 P000.0217;15798 P000.0226;15832 P000.0218"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows01328
end
