module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08256
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (169359) 67108864, degreeTerms% "07103 1;07107 -1;17035 -1;17466 -1;19438 -1;20065 -1;20118 -1;20238 -1;23667 -1;23730 -1;24715 -2;25087 -2;26600 -2;28191 -2;28480 -2;28712 -2;32643 -2;32776 -2;34717 -1;34752 -1;35139 -1;35170 -1;35195 -1;35226 -1;35377 -1;35438 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07107 B08256.197;17035 B08256.230;17466 B08256.199;19438 B08256.231;20065 B08256.201;20118 B08256.232;20238 B08256.203;23667 B08256.233;23730 B08256.205;24715 B08256.234;25087 B08256.207;26600 B08256.235;28191 B08256.209;28480 B08256.236;28712 B08256.211;32643 B08256.237;32776 B08256.213;24715 B08256.238;25087 B08256.215;26600 B08256.239;28191 B08256.217;28480 B08256.240;28712 B08256.219;32643 B08256.241;32776 B08256.221;34717 B08256.242;34752 B08256.223;35139 B08256.243;35170 B08256.225;35195 B08256.244;35226 B08256.227;35377 B08256.245;35438 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (207399) 67108864, degreeTerms% "07103 1;07106 -1;17734 -1;19407 -1;19438 -1;20065 -1;23502 -1;23548 -1;23667 -1;23730 -1;22715 -2;26545 -2;26600 -2;28191 -2;32156 -2;32267 -2;32643 -2;32776 -2;30491 -1;34872 -1;35139 -1;35170 -1;35275 -1;35326 -1;35377 -1;35438 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07106 B08256.197;17734 B08256.246;19407 B08256.200;19438 B08256.231;20065 B08256.201;23502 B08256.247;23548 B08256.204;23667 B08256.233;23730 B08256.205;22715 B08256.248;26545 B08256.208;26600 B08256.235;28191 B08256.209;32156 B08256.249;32267 B08256.212;32643 B08256.237;32776 B08256.213;22715 B08256.250;26545 B08256.216;26600 B08256.239;28191 B08256.217;32156 B08256.251;32267 B08256.220;32643 B08256.241;32776 B08256.221;30491 B08256.252;34872 B08256.224;35139 B08256.243;35170 B08256.225;35275 B08256.253;35326 B08256.228;35377 B08256.245;35438 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (580555) 67108864, degreeTerms% "07103 1;07105 -1;19393 -1;19905 -1;20118 -1;20238 -1;23502 -1;23548 -1;23667 -1;23730 -1;27513 -2;27638 -2;28480 -2;28712 -2;32156 -2;32267 -2;32643 -2;32776 -2;34928 -1;34970 -1;35195 -1;35226 -1;35275 -1;35326 -1;35377 -1;35438 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07105 B08256.197;19393 B08256.254;19905 B08256.202;20118 B08256.232;20238 B08256.203;23502 B08256.247;23548 B08256.204;23667 B08256.233;23730 B08256.205;27513 B08256.255;27638 B08256.210;28480 B08256.236;28712 B08256.211;32156 B08256.249;32267 B08256.212;32643 B08256.237;32776 B08256.213;27513 B08256.256;27638 B08256.218;28480 B08256.240;28712 B08256.219;32156 B08256.251;32267 B08256.220;32643 B08256.241;32776 B08256.221;34928 B08256.257;34970 B08256.226;35195 B08256.244;35226 B08256.227;35275 B08256.253;35326 B08256.228;35377 B08256.245;35438 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-334841) 67108864, degreeTerms% "07103 1;07104 -1;21845 -1;24518 -1;24715 -1;25087 -1;22715 -1;26545 -1;26600 -1;28191 -1;27513 -1;27638 -1;28480 -1;28712 -1;32156 -1;32267 -1;32643 -1;32776 -1;28097 -1;34687 -1;34717 -1;34752 -1;30491 -1;34872 -1;35139 -1;35170 -1;34928 -1;34970 -1;35195 -1;35226 -1;35275 -1;35326 -1;35377 -1;35438 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07104 B08256.258;21845 B08256.259;24518 B08256.206;24715 B08256.234;25087 B08256.207;22715 B08256.248;26545 B08256.208;26600 B08256.235;28191 B08256.209;27513 B08256.255;27638 B08256.210;28480 B08256.236;28712 B08256.211;32156 B08256.249;32267 B08256.212;32643 B08256.237;32776 B08256.213;28097 B08256.260;34687 B08256.222;34717 B08256.242;34752 B08256.223;30491 B08256.252;34872 B08256.224;35139 B08256.243;35170 B08256.225;34928 B08256.257;34970 B08256.226;35195 B08256.244;35226 B08256.227;35275 B08256.253;35326 B08256.228;35377 B08256.245;35438 B08256.229"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-334841) 67108864, degreeTerms% "07103 1;07104 -1;21845 -1;24518 -1;24715 -1;25087 -1;22715 -1;26545 -1;26600 -1;28191 -1;27513 -1;27638 -1;28480 -1;28712 -1;32156 -1;32267 -1;32643 -1;32776 -1;28097 -1;34687 -1;34717 -1;34752 -1;30491 -1;34872 -1;35139 -1;35170 -1;34928 -1;34970 -1;35195 -1;35226 -1;35275 -1;35326 -1;35377 -1;35438 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1272653) 33554432, degreeTerms% "00560 1;00570 -1;01477 -1;01770 -1;02815 -1;03301 -1;02855 -1;03318 -1;03557 -1;03680 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00570 B08256.150;01477 B08256.159;01770 B08256.152;02815 B08256.160;03301 B08256.154;02855 B08256.161;03318 B08256.156;03557 B08256.263;03680 B08256.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-350537) 8388608, degreeTerms% "00560 1;00566 -1;01509 -1;01770 -1;02871 -1;03301 -1;02892 -1;03318 -1;03571 -1;03680 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00566 B08256.150;01509 B08256.151;01770 B08256.152;02871 B08256.153;03301 B08256.154;02892 B08256.155;03318 B08256.156;03571 B08256.157;03680 B08256.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2257261) 67108864, degreeTerms% "00560 1;00563 -1;02096 -1;02815 -1;02871 -1;03301 -1;03203 -1;03557 -1;03571 -1;03680 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00563 B08256.150;02096 B08256.164;02815 B08256.160;02871 B08256.153;03301 B08256.154;03203 B08256.165;03557 B08256.263;03571 B08256.157;03680 B08256.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4796641) 67108864, degreeTerms% "00560 1;00561 -1;02228 -1;02855 -1;02892 -1;03318 -1;03203 -1;03557 -1;03571 -1;03680 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00561 B08256.150;02228 B08256.264;02855 B08256.161;02892 B08256.155;03318 B08256.156;03203 B08256.165;03557 B08256.263;03571 B08256.157;03680 B08256.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-318673) 16777216, degreeTerms% "01463 1;01478 -1;04133 -1;04378 -1;07311 -1;07888 -1;05694 -1;06818 -1;10065 -1;10740 -1;05706 -1;06825 -1;10079 -1;10754 -1;08490 -1;09370 -1;11308 -1;11643 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01478 B08256.159;04133 B08256.166;04378 B08256.167;05694 B08256.168;06818 B08256.169;05706 B08256.170;06825 B08256.171;08490 B08256.265;09370 B08256.173;07311 B08256.174;07888 B08256.175;10065 B08256.176;10740 B08256.177;10079 B08256.178;10754 B08256.179;11308 B08256.180;11643 B08256.181"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-130051) 67108864, degreeTerms% "01463 1;01473 -1;04260 -1;04378 -1;07640 -1;07888 -1;06411 -1;06818 -1;10420 -1;10740 -1;06418 -1;06825 -1;10434 -1;10754 -1;09185 -1;09370 -1;11488 -1;11643 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01473 B08256.159;04260 B08256.182;04378 B08256.167;06411 B08256.183;06818 B08256.169;06418 B08256.184;06825 B08256.171;09185 B08256.185;09370 B08256.173;07640 B08256.186;07888 B08256.175;10420 B08256.187;10740 B08256.177;10434 B08256.188;10754 B08256.179;11488 B08256.189;11643 B08256.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2085) 8388608, degreeTerms% "01463 1;01464 -1;07113 -1;07311 -1;07640 -1;07888 -1;09808 -1;10065 -1;10420 -1;10740 -1;09822 -1;10079 -1;10434 -1;10754 -1;11083 -1;11308 -1;11488 -1;11643 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01464 B08256.159;07113 B08256.190;07311 B08256.174;07640 B08256.186;07888 B08256.175;09808 B08256.191;10065 B08256.176;10420 B08256.187;10740 B08256.177;09822 B08256.192;10079 B08256.178;10434 B08256.188;10754 B08256.179;11083 B08256.193;11308 B08256.180;11488 B08256.189;11643 B08256.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-399965) 67108864, degreeTerms% "01463 1;01469 -1;05221 -1;05694 -1;06411 -1;06818 -1;09808 -1;10065 -1;10420 -1;10740 -1;08351 -1;08490 -1;09185 -1;09370 -1;11083 -1;11308 -1;11488 -1;11643 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01469 B08256.159;05221 B08256.195;05694 B08256.168;06411 B08256.183;06818 B08256.169;08351 B08256.196;08490 B08256.265;09185 B08256.185;09370 B08256.173;09808 B08256.191;10065 B08256.176;10420 B08256.187;10740 B08256.177;11083 B08256.193;11308 B08256.180;11488 B08256.189;11643 B08256.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-689981) 67108864, degreeTerms% "01463 1;01466 -1;05270 -1;05706 -1;06418 -1;06825 -1;09822 -1;10079 -1;10434 -1;10754 -1;08351 -1;08490 -1;09185 -1;09370 -1;11083 -1;11308 -1;11488 -1;11643 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01466 B08256.159;05270 B08256.266;05706 B08256.170;06418 B08256.184;06825 B08256.171;08351 B08256.196;08490 B08256.265;09185 B08256.185;09370 B08256.173;09822 B08256.192;10079 B08256.178;10434 B08256.188;10754 B08256.179;11083 B08256.193;11308 B08256.180;11488 B08256.189;11643 B08256.181"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1371561) 33554432, degreeTerms% "07109 1;07115 -1;16793 -1;17467 -1;19423 -1;20067 -1;19906 -1;20239 -1;23549 -1;23731 -1;24517 -1;25088 -1;26570 -1;28193 -1;27637 -1;28711 -1;32268 -1;32777 -1;24520 -1;25089 -1;26572 -1;28194 -1;27639 -1;28713 -1;32269 -1;32778 -1;34688 -1;34753 -1;34873 -1;35171 -1;34971 -1;35227 -1;35327 -1;35439 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07115 B08256.197;16793 B08256.198;17467 B08256.199;19423 B08256.200;20067 B08256.201;19906 B08256.202;20239 B08256.203;23549 B08256.204;23731 B08256.205;24517 B08256.206;25088 B08256.207;26570 B08256.208;28193 B08256.209;27637 B08256.210;28711 B08256.211;32268 B08256.212;32777 B08256.213;24520 B08256.214;25089 B08256.215;26572 B08256.216;28194 B08256.217;27639 B08256.218;28713 B08256.219;32269 B08256.220;32778 B08256.221;34688 B08256.267;34753 B08256.223;34873 B08256.224;35171 B08256.225;34971 B08256.226;35227 B08256.227;35327 B08256.228;35439 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (284467) 67108864, degreeTerms% "07109 1;07114 -1;17036 -1;17467 -1;19456 -1;20067 -1;20119 -1;20239 -1;23668 -1;23731 -1;24716 -1;25088 -1;26628 -1;28193 -1;28479 -1;28711 -1;32644 -1;32777 -1;24717 -1;25089 -1;26629 -1;28194 -1;28481 -1;28713 -1;32645 -1;32778 -1;34718 -1;34753 -1;35140 -1;35171 -1;35196 -1;35227 -1;35378 -1;35439 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07114 B08256.197;17036 B08256.230;17467 B08256.199;19456 B08256.231;20067 B08256.201;20119 B08256.232;20239 B08256.203;23668 B08256.233;23731 B08256.205;24716 B08256.234;25088 B08256.207;26628 B08256.235;28193 B08256.209;28479 B08256.236;28711 B08256.211;32644 B08256.237;32777 B08256.213;24717 B08256.238;25089 B08256.215;26629 B08256.239;28194 B08256.217;28481 B08256.240;28713 B08256.219;32645 B08256.241;32778 B08256.221;34718 B08256.242;34753 B08256.223;35140 B08256.243;35171 B08256.225;35196 B08256.244;35227 B08256.227;35378 B08256.245;35439 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1286419) 33554432, degreeTerms% "07109 1;07113 -1;17743 -1;19423 -1;19456 -1;20067 -1;23503 -1;23549 -1;23668 -1;23731 -1;22736 -1;26570 -1;26628 -1;28193 -1;32157 -1;32268 -1;32644 -1;32777 -1;22749 -1;26572 -1;26629 -1;28194 -1;32158 -1;32269 -1;32645 -1;32778 -1;30509 -1;34873 -1;35140 -1;35171 -1;35276 -1;35327 -1;35378 -1;35439 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07113 B08256.197;17743 B08256.246;19423 B08256.200;19456 B08256.231;20067 B08256.201;23503 B08256.247;23549 B08256.204;23668 B08256.233;23731 B08256.205;22736 B08256.248;26570 B08256.208;26628 B08256.235;28193 B08256.209;32157 B08256.249;32268 B08256.212;32644 B08256.237;32777 B08256.213;22749 B08256.250;26572 B08256.216;26629 B08256.239;28194 B08256.217;32158 B08256.251;32269 B08256.220;32645 B08256.241;32778 B08256.221;30509 B08256.252;34873 B08256.224;35140 B08256.243;35171 B08256.225;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2480151) 33554432, degreeTerms% "07109 1;07112 -1;19392 -1;19906 -1;20119 -1;20239 -1;23503 -1;23549 -1;23668 -1;23731 -1;27511 -1;27637 -1;28479 -1;28711 -1;32157 -1;32268 -1;32644 -1;32777 -1;27512 -1;27639 -1;28481 -1;28713 -1;32158 -1;32269 -1;32645 -1;32778 -1;34929 -1;34971 -1;35196 -1;35227 -1;35276 -1;35327 -1;35378 -1;35439 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07112 B08256.197;19392 B08256.254;19906 B08256.202;20119 B08256.232;20239 B08256.203;23503 B08256.247;23549 B08256.204;23668 B08256.233;23731 B08256.205;27511 B08256.255;27637 B08256.210;28479 B08256.236;28711 B08256.211;32157 B08256.249;32268 B08256.212;32644 B08256.237;32777 B08256.213;27512 B08256.256;27639 B08256.218;28481 B08256.240;28713 B08256.219;32158 B08256.251;32269 B08256.220;32645 B08256.241;32778 B08256.221;34929 B08256.257;34971 B08256.226;35196 B08256.244;35227 B08256.227;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2828103) 67108864, degreeTerms% "07109 1;07111 -1;21827 -1;24517 -1;24716 -1;25088 -1;22736 -1;26570 -1;26628 -1;28193 -1;27511 -1;27637 -1;28479 -1;28711 -1;32157 -1;32268 -1;32644 -1;32777 -1;28082 -1;34688 -1;34718 -1;34753 -1;30509 -1;34873 -1;35140 -1;35171 -1;34929 -1;34971 -1;35196 -1;35227 -1;35276 -1;35327 -1;35378 -1;35439 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07111 B08256.197;21827 B08256.259;24517 B08256.206;24716 B08256.234;25088 B08256.207;22736 B08256.248;26570 B08256.208;26628 B08256.235;28193 B08256.209;27511 B08256.255;27637 B08256.210;28479 B08256.236;28711 B08256.211;32157 B08256.249;32268 B08256.212;32644 B08256.237;32777 B08256.213;28082 B08256.260;34688 B08256.267;34718 B08256.242;34753 B08256.223;30509 B08256.252;34873 B08256.224;35140 B08256.243;35171 B08256.225;34929 B08256.257;34971 B08256.226;35196 B08256.244;35227 B08256.227;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (27565) 33554432, degreeTerms% "07109 1;07110 -1;21853 -1;24520 -1;24717 -1;25089 -1;22749 -1;26572 -1;26629 -1;28194 -1;27512 -1;27639 -1;28481 -1;28713 -1;32158 -1;32269 -1;32645 -1;32778 -1;28082 -1;34688 -1;34718 -1;34753 -1;30509 -1;34873 -1;35140 -1;35171 -1;34929 -1;34971 -1;35196 -1;35227 -1;35276 -1;35327 -1;35378 -1;35439 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07110 B08256.197;21853 B08256.268;24520 B08256.214;24717 B08256.238;25089 B08256.215;22749 B08256.250;26572 B08256.216;26629 B08256.239;28194 B08256.217;27512 B08256.256;27639 B08256.218;28481 B08256.240;28713 B08256.219;32158 B08256.251;32269 B08256.220;32645 B08256.241;32778 B08256.221;28082 B08256.260;34688 B08256.267;34718 B08256.242;34753 B08256.223;30509 B08256.252;34873 B08256.224;35140 B08256.243;35171 B08256.225;34929 B08256.257;34971 B08256.226;35196 B08256.244;35227 B08256.227;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2374691) 67108864, degreeTerms% "00550 1;00556 -1;01514 -1;01766 -1;02876 -1;03296 -1;02897 -1;03314 -1;03576 -1;03675 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00556 B08256.150;01514 B08256.151;01766 B08256.152;02876 B08256.153;03296 B08256.154;02897 B08256.155;03314 B08256.156;03576 B08256.157;03675 B08256.158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-452873) 16777216, degreeTerms% "00550 1;00566 -1;01472 -1;01766 -1;02810 -1;03296 -1;02850 -1;03314 -1;03551 -1;03675 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00566 B08256.150;01472 B08256.159;01766 B08256.152;02810 B08256.269;03296 B08256.154;02850 B08256.161;03314 B08256.156;03551 B08256.263;03675 B08256.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2786615) 67108864, degreeTerms% "00550 1;00553 -1;02092 -1;02876 -1;02810 -1;03296 -1;03200 -1;03576 -1;03551 -1;03675 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00553 B08256.150;02092 B08256.164;02810 B08256.269;02876 B08256.153;03296 B08256.154;03200 B08256.165;03551 B08256.263;03576 B08256.157;03675 B08256.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1923447) 33554432, degreeTerms% "00550 1;00551 -1;02224 -1;02897 -1;02850 -1;03314 -1;03200 -1;03576 -1;03551 -1;03675 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00551 B08256.150;02224 B08256.264;02850 B08256.161;02897 B08256.155;03314 B08256.156;03200 B08256.165;03551 B08256.263;03576 B08256.157;03675 B08256.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-528277) 33554432, degreeTerms% "01500 1;01515 -1;04145 -1;04389 -1;07317 -1;07901 -1;05720 -1;06837 -1;10086 -1;10768 -1;05727 -1;06844 -1;10093 -1;10775 -1;08501 -1;09389 -1;11334 -1;11674 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01515 B08256.159;04145 B08256.166;04389 B08256.167;05720 B08256.168;06837 B08256.169;05727 B08256.170;06844 B08256.171;08501 B08256.172;09389 B08256.173;07317 B08256.174;07901 B08256.175;10086 B08256.176;10768 B08256.177;10093 B08256.178;10775 B08256.179;11334 B08256.180;11674 B08256.181"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (374891) 33554432, degreeTerms% "01500 1;01510 -1;04261 -1;04389 -1;07641 -1;07901 -1;06432 -1;06837 -1;10448 -1;10768 -1;06446 -1;06844 -1;10455 -1;10775 -1;09204 -1;09389 -1;11519 -1;11674 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01510 B08256.159;04261 B08256.270;04389 B08256.167;06432 B08256.183;06837 B08256.169;06446 B08256.184;06844 B08256.171;09204 B08256.185;09389 B08256.173;07641 B08256.271;07901 B08256.175;10448 B08256.187;10768 B08256.177;10455 B08256.188;10775 B08256.179;11519 B08256.189;11674 B08256.181"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1140217) 67108864, degreeTerms% "01500 1;01501 -1;07120 -1;07317 -1;07641 -1;07901 -1;09829 -1;10086 -1;10448 -1;10768 -1;09836 -1;10093 -1;10455 -1;10775 -1;11109 -1;11334 -1;11519 -1;11674 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01501 B08256.159;07120 B08256.190;07317 B08256.174;07641 B08256.271;07901 B08256.175;09829 B08256.191;10086 B08256.176;10448 B08256.187;10768 B08256.177;09836 B08256.192;10093 B08256.178;10455 B08256.188;10775 B08256.179;11109 B08256.193;11334 B08256.180;11519 B08256.189;11674 B08256.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (223867) 67108864, degreeTerms% "01500 1;01506 -1;05284 -1;05720 -1;06432 -1;06837 -1;09829 -1;10086 -1;10448 -1;10768 -1;08405 -1;08501 -1;09204 -1;09389 -1;11109 -1;11334 -1;11519 -1;11674 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01506 B08256.159;05284 B08256.195;05720 B08256.168;06432 B08256.183;06837 B08256.169;08405 B08256.196;08501 B08256.172;09204 B08256.185;09389 B08256.173;09829 B08256.191;10086 B08256.176;10448 B08256.187;10768 B08256.177;11109 B08256.193;11334 B08256.180;11519 B08256.189;11674 B08256.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1681) 2097152, degreeTerms% "01500 1;01503 -1;05298 -1;05727 -1;06446 -1;06844 -1;09836 -1;10093 -1;10455 -1;10775 -1;08405 -1;08501 -1;09204 -1;09389 -1;11109 -1;11334 -1;11519 -1;11674 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01503 B08256.159;05298 B08256.266;05727 B08256.170;06446 B08256.184;06844 B08256.171;08405 B08256.196;08501 B08256.172;09204 B08256.185;09389 B08256.173;09836 B08256.192;10093 B08256.178;10455 B08256.188;10775 B08256.179;11109 B08256.193;11334 B08256.180;11519 B08256.189;11674 B08256.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-163941) 16777216, degreeTerms% "07116 1;07122 -1;16795 -1;17468 -1;19425 -1;20069 -1;19907 -1;20241 -1;23550 -1;23733 -1;24521 -1;25090 -1;26573 -1;28196 -1;27640 -1;28715 -1;32270 -1;32780 -1;24522 -1;25091 -1;26574 -1;28197 -1;27641 -1;28716 -1;32271 -1;32781 -1;34689 -1;34755 -1;34876 -1;35175 -1;34974 -1;35231 -1;35328 -1;35440 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07122 B08256.197;16795 B08256.198;17468 B08256.199;19425 B08256.200;20069 B08256.201;19907 B08256.202;20241 B08256.203;23550 B08256.204;23733 B08256.205;24521 B08256.206;25090 B08256.207;26573 B08256.208;28196 B08256.209;27640 B08256.210;28715 B08256.211;32270 B08256.212;32780 B08256.213;24522 B08256.214;25091 B08256.215;26574 B08256.216;28197 B08256.217;27641 B08256.218;28716 B08256.219;32271 B08256.220;32781 B08256.221;34689 B08256.222;34755 B08256.223;34876 B08256.224;35175 B08256.225;34974 B08256.226;35231 B08256.227;35328 B08256.228;35440 B08256.229"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (72625) 4194304, degreeTerms% "07116 1;07121 -1;17033 -1;17468 -1;19454 -1;20069 -1;20119 -1;20241 -1;23668 -1;23733 -1;24712 -1;25090 -1;26625 -1;28196 -1;28483 -1;28715 -1;32647 -1;32780 -1;24714 -1;25091 -1;26627 -1;28197 -1;28484 -1;28716 -1;32648 -1;32781 -1;34720 -1;34755 -1;35144 -1;35175 -1;35200 -1;35231 -1;35379 -1;35440 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07121 B08256.197;17033 B08256.230;17468 B08256.199;19454 B08256.231;20069 B08256.201;20119 B08256.272;20241 B08256.203;23668 B08256.273;23733 B08256.205;24712 B08256.234;25090 B08256.207;26625 B08256.235;28196 B08256.209;28483 B08256.236;28715 B08256.211;32647 B08256.237;32780 B08256.213;24714 B08256.238;25091 B08256.215;26627 B08256.239;28197 B08256.217;28484 B08256.240;28716 B08256.219;32648 B08256.241;32781 B08256.221;34720 B08256.242;34755 B08256.223;35144 B08256.243;35175 B08256.225;35200 B08256.244;35231 B08256.227;35379 B08256.245;35440 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (47573) 67108864, degreeTerms% "07116 1;07120 -1;17744 -1;19425 -1;19454 -1;20069 -1;23504 -1;23550 -1;23668 -1;23733 -1;22741 -1;26573 -1;26625 -1;28196 -1;32159 -1;32270 -1;32647 -1;32780 -1;22750 -1;26574 -1;26627 -1;28197 -1;32160 -1;32271 -1;32648 -1;32781 -1;30514 -1;34876 -1;35144 -1;35175 -1;35277 -1;35328 -1;35379 -1;35440 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07120 B08256.197;17744 B08256.246;19425 B08256.200;19454 B08256.231;20069 B08256.201;23504 B08256.247;23550 B08256.204;23668 B08256.273;23733 B08256.205;22741 B08256.248;26573 B08256.208;26625 B08256.235;28196 B08256.209;32159 B08256.249;32270 B08256.212;32647 B08256.237;32780 B08256.213;22750 B08256.250;26574 B08256.216;26627 B08256.239;28197 B08256.217;32160 B08256.251;32271 B08256.220;32648 B08256.241;32781 B08256.221;30514 B08256.252;34876 B08256.224;35144 B08256.243;35175 B08256.225;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (274075) 33554432, degreeTerms% "07116 1;07119 -1;19394 -1;19907 -1;20119 -1;20241 -1;23504 -1;23550 -1;23668 -1;23733 -1;27516 -1;27640 -1;28483 -1;28715 -1;32159 -1;32270 -1;32647 -1;32780 -1;27517 -1;27641 -1;28484 -1;28716 -1;32160 -1;32271 -1;32648 -1;32781 -1;34932 -1;34974 -1;35200 -1;35231 -1;35277 -1;35328 -1;35379 -1;35440 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07119 B08256.197;19394 B08256.254;19907 B08256.202;20119 B08256.272;20241 B08256.203;23504 B08256.247;23550 B08256.204;23668 B08256.273;23733 B08256.205;27516 B08256.255;27640 B08256.210;28483 B08256.236;28715 B08256.211;32159 B08256.249;32270 B08256.212;32647 B08256.237;32780 B08256.213;27517 B08256.256;27641 B08256.218;28484 B08256.240;28716 B08256.219;32160 B08256.251;32271 B08256.220;32648 B08256.241;32781 B08256.221;34932 B08256.257;34974 B08256.226;35200 B08256.244;35231 B08256.227;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (145569) 67108864, degreeTerms% "07116 1;07118 -1;21834 -1;24521 -1;24712 -1;25090 -1;22741 -1;26573 -1;26625 -1;28196 -1;27516 -1;27640 -1;28483 -1;28715 -1;32159 -1;32270 -1;32647 -1;32780 -1;28089 -1;34689 -1;34720 -1;34755 -1;30514 -1;34876 -1;35144 -1;35175 -1;34932 -1;34974 -1;35200 -1;35231 -1;35277 -1;35328 -1;35379 -1;35440 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07118 B08256.197;21834 B08256.259;24521 B08256.206;24712 B08256.234;25090 B08256.207;22741 B08256.248;26573 B08256.208;26625 B08256.235;28196 B08256.209;27516 B08256.255;27640 B08256.210;28483 B08256.236;28715 B08256.211;32159 B08256.249;32270 B08256.212;32647 B08256.237;32780 B08256.213;28089 B08256.260;34689 B08256.222;34720 B08256.242;34755 B08256.223;30514 B08256.252;34876 B08256.224;35144 B08256.243;35175 B08256.225;34932 B08256.257;34974 B08256.226;35200 B08256.244;35231 B08256.227;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-114449) 33554432, degreeTerms% "07116 1;07117 -1;21854 -1;24522 -1;24714 -1;25091 -1;22750 -1;26574 -1;26627 -1;28197 -1;27517 -1;27641 -1;28484 -1;28716 -1;32160 -1;32271 -1;32648 -1;32781 -1;28089 -1;34689 -1;34720 -1;34755 -1;30514 -1;34876 -1;35144 -1;35175 -1;34932 -1;34974 -1;35200 -1;35231 -1;35277 -1;35328 -1;35379 -1;35440 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07117 B08256.197;21854 B08256.268;24522 B08256.214;24714 B08256.238;25091 B08256.215;22750 B08256.250;26574 B08256.216;26627 B08256.239;28197 B08256.217;27517 B08256.256;27641 B08256.218;28484 B08256.240;28716 B08256.219;32160 B08256.251;32271 B08256.220;32648 B08256.241;32781 B08256.221;28089 B08256.260;34689 B08256.222;34720 B08256.242;34755 B08256.223;30514 B08256.252;34876 B08256.224;35144 B08256.243;35175 B08256.225;34932 B08256.257;34974 B08256.226;35200 B08256.244;35231 B08256.227;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (4889) 2097152, degreeTerms% "07123 1;07128 -1;16796 -1;17469 -1;19418 -1;20071 -1;19908 -1;20243 -1;23552 -1;23736 -1;24524 -2;25092 -2;26562 -2;28199 -2;27643 -2;28718 -2;32275 -2;32785 -2;34691 -1;34757 -1;34877 -1;35176 -1;34975 -1;35232 -1;35329 -1;35441 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07128 B08256.197;16796 B08256.198;17469 B08256.199;19418 B08256.200;20071 B08256.201;19908 B08256.202;20243 B08256.203;23552 B08256.204;23736 B08256.205;24524 B08256.206;25092 B08256.207;26562 B08256.208;28199 B08256.209;27643 B08256.210;28718 B08256.211;32275 B08256.212;32785 B08256.213;24524 B08256.214;25092 B08256.215;26562 B08256.216;28199 B08256.217;27643 B08256.218;28718 B08256.219;32275 B08256.220;32785 B08256.221;34691 B08256.222;34757 B08256.223;34877 B08256.224;35176 B08256.225;34975 B08256.226;35232 B08256.227;35329 B08256.228;35441 B08256.229"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-367479) 33554432, degreeTerms% "07123 1;07127 -1;17037 -1;17469 -1;19449 -1;20071 -1;20120 -1;20243 -1;23670 -1;23736 -1;24718 -2;25092 -2;26617 -2;28199 -2;28486 -2;28718 -2;32652 -2;32785 -2;34722 -1;34757 -1;35145 -1;35176 -1;35201 -1;35232 -1;35380 -1;35441 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07127 B08256.197;17037 B08256.230;17469 B08256.199;19449 B08256.231;20071 B08256.201;20120 B08256.272;20243 B08256.203;23670 B08256.273;23736 B08256.205;24718 B08256.234;25092 B08256.207;26617 B08256.235;28199 B08256.209;28486 B08256.236;28718 B08256.211;32652 B08256.237;32785 B08256.213;24718 B08256.238;25092 B08256.215;26617 B08256.239;28199 B08256.217;28486 B08256.240;28718 B08256.219;32652 B08256.241;32785 B08256.221;34722 B08256.242;34757 B08256.223;35145 B08256.243;35176 B08256.225;35201 B08256.244;35232 B08256.227;35380 B08256.245;35441 B08256.229"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-827225) 67108864, degreeTerms% "07123 1;07126 -1;17739 -1;19418 -1;19449 -1;20071 -1;23505 -1;23552 -1;23670 -1;23736 -1;22730 -2;26562 -2;26617 -2;28199 -2;32164 -2;32275 -2;32652 -2;32785 -2;30502 -1;34877 -1;35145 -1;35176 -1;35278 -1;35329 -1;35380 -1;35441 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07126 B08256.197;17739 B08256.246;19418 B08256.200;19449 B08256.231;20071 B08256.201;23505 B08256.247;23552 B08256.204;23670 B08256.273;23736 B08256.205;22730 B08256.248;26562 B08256.208;26617 B08256.235;28199 B08256.209;32164 B08256.249;32275 B08256.212;32652 B08256.237;32785 B08256.213;22730 B08256.250;26562 B08256.216;26617 B08256.239;28199 B08256.217;32164 B08256.251;32275 B08256.220;32652 B08256.241;32785 B08256.221;30502 B08256.252;34877 B08256.224;35145 B08256.243;35176 B08256.225;35278 B08256.253;35329 B08256.228;35380 B08256.245;35441 B08256.229"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-563369) 33554432, degreeTerms% "07123 1;07125 -1;19382 -1;19908 -1;20120 -1;20243 -1;23505 -1;23552 -1;23670 -1;23736 -1;27515 -2;27643 -2;28486 -2;28718 -2;32164 -2;32275 -2;32652 -2;32785 -2;34933 -1;34975 -1;35201 -1;35232 -1;35278 -1;35329 -1;35380 -1;35441 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07125 B08256.197;19382 B08256.254;19908 B08256.202;20120 B08256.272;20243 B08256.203;23505 B08256.247;23552 B08256.204;23670 B08256.273;23736 B08256.205;27515 B08256.255;27643 B08256.210;28486 B08256.236;28718 B08256.211;32164 B08256.249;32275 B08256.212;32652 B08256.237;32785 B08256.213;27515 B08256.256;27643 B08256.218;28486 B08256.240;28718 B08256.219;32164 B08256.251;32275 B08256.220;32652 B08256.241;32785 B08256.221;34933 B08256.257;34975 B08256.226;35201 B08256.244;35232 B08256.227;35278 B08256.253;35329 B08256.228;35380 B08256.245;35441 B08256.229"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (503177) 67108864, degreeTerms% "07123 1;07124 -1;21849 -1;24524 -1;24718 -1;25092 -1;22730 -1;26562 -1;26617 -1;28199 -1;27515 -1;27643 -1;28486 -1;28718 -1;32164 -1;32275 -1;32652 -1;32785 -1;28099 -1;34691 -1;34722 -1;34757 -1;30502 -1;34877 -1;35145 -1;35176 -1;34933 -1;34975 -1;35201 -1;35232 -1;35278 -1;35329 -1;35380 -1;35441 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07124 B08256.258;21849 B08256.259;24524 B08256.206;24718 B08256.234;25092 B08256.207;22730 B08256.248;26562 B08256.208;26617 B08256.235;28199 B08256.209;27515 B08256.255;27643 B08256.210;28486 B08256.236;28718 B08256.211;32164 B08256.249;32275 B08256.212;32652 B08256.237;32785 B08256.213;28099 B08256.260;34691 B08256.222;34722 B08256.242;34757 B08256.223;30502 B08256.252;34877 B08256.224;35145 B08256.243;35176 B08256.225;34933 B08256.257;34975 B08256.226;35201 B08256.244;35232 B08256.227;35278 B08256.253;35329 B08256.228;35380 B08256.245;35441 B08256.229"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (503177) 67108864, degreeTerms% "07123 1;07124 -1;21849 -1;24524 -1;24718 -1;25092 -1;22730 -1;26562 -1;26617 -1;28199 -1;27515 -1;27643 -1;28486 -1;28718 -1;32164 -1;32275 -1;32652 -1;32785 -1;28099 -1;34691 -1;34722 -1;34757 -1;30502 -1;34877 -1;35145 -1;35176 -1;34933 -1;34975 -1;35201 -1;35232 -1;35278 -1;35329 -1;35380 -1;35441 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-17923) 8388608, degreeTerms% "01621 1;01632 -1;04182 -1;04426 -1;07328 -1;07951 -1;05781 -2;06942 -2;10140 -2;10827 -2;08515 -1;09440 -1;11396 -1;11733 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01632 B08256.159;04182 B08256.261;04426 B08256.167;05781 B08256.168;06942 B08256.169;05781 B08256.170;06942 B08256.171;08515 B08256.265;09440 B08256.173;07328 B08256.262;07951 B08256.175;10140 B08256.176;10827 B08256.177;10140 B08256.178;10827 B08256.179;11396 B08256.180;11733 B08256.181"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-918153) 67108864, degreeTerms% "01621 1;01628 -1;04309 -1;04426 -1;07650 -1;07951 -1;06551 -2;06942 -2;10532 -2;10827 -2;09273 -1;09440 -1;11578 -1;11733 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01628 B08256.159;04309 B08256.182;04426 B08256.167;06551 B08256.183;06942 B08256.169;06551 B08256.184;06942 B08256.171;09273 B08256.185;09440 B08256.173;07650 B08256.186;07951 B08256.175;10532 B08256.187;10827 B08256.177;10532 B08256.188;10827 B08256.179;11578 B08256.189;11733 B08256.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-389329) 16777216, degreeTerms% "01621 1;01622 -1;07132 -1;07328 -1;07650 -1;07951 -1;09906 -2;10140 -2;10532 -2;10827 -2;11171 -1;11396 -1;11578 -1;11733 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01622 B08256.159;07132 B08256.190;07328 B08256.262;07650 B08256.186;07951 B08256.175;09906 B08256.191;10140 B08256.176;10532 B08256.187;10827 B08256.177;09906 B08256.192;10140 B08256.178;10532 B08256.188;10827 B08256.179;11171 B08256.193;11396 B08256.180;11578 B08256.189;11733 B08256.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-951677) 67108864, degreeTerms% "01621 1;01624 -1;05340 -1;05781 -1;06551 -1;06942 -1;09906 -1;10140 -1;10532 -1;10827 -1;08419 -1;08515 -1;09273 -1;09440 -1;11171 -1;11396 -1;11578 -1;11733 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01624 B08256.194;05340 B08256.195;05781 B08256.168;06551 B08256.183;06942 B08256.169;08419 B08256.196;08515 B08256.265;09273 B08256.185;09440 B08256.173;09906 B08256.191;10140 B08256.176;10532 B08256.187;10827 B08256.177;11171 B08256.193;11396 B08256.180;11578 B08256.189;11733 B08256.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-951677) 67108864, degreeTerms% "01621 1;01624 -1;05340 -1;05781 -1;06551 -1;06942 -1;09906 -1;10140 -1;10532 -1;10827 -1;08419 -1;08515 -1;09273 -1;09440 -1;11171 -1;11396 -1;11578 -1;11733 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1751975) 33554432, degreeTerms% "07129 1;07134 -1;16797 -1;17470 -1;19404 -1;20072 -1;19909 -1;20251 -1;23553 -1;23745 -1;24525 -2;25094 -2;26542 -2;28201 -2;27662 -2;28739 -2;32286 -2;32797 -2;34692 -1;34758 -1;34878 -1;35177 -1;34976 -1;35233 -1;35330 -1;35442 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07134 B08256.197;16797 B08256.198;17470 B08256.199;19404 B08256.200;20072 B08256.201;19909 B08256.202;20251 B08256.203;23553 B08256.204;23745 B08256.205;24525 B08256.206;25094 B08256.207;26542 B08256.208;28201 B08256.209;27662 B08256.210;28739 B08256.211;32286 B08256.212;32797 B08256.213;24525 B08256.214;25094 B08256.215;26542 B08256.216;28201 B08256.217;27662 B08256.218;28739 B08256.219;32286 B08256.220;32797 B08256.221;34692 B08256.267;34758 B08256.223;34878 B08256.224;35177 B08256.225;34976 B08256.226;35233 B08256.227;35330 B08256.228;35442 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-428833) 67108864, degreeTerms% "07129 1;07133 -1;17049 -1;17470 -1;19435 -1;20072 -1;20121 -1;20251 -1;23671 -1;23745 -1;24741 -2;25094 -2;26597 -2;28201 -2;28497 -2;28739 -2;32653 -2;32797 -2;34723 -1;34758 -1;35146 -1;35177 -1;35202 -1;35233 -1;35381 -1;35442 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07133 B08256.197;17049 B08256.230;17470 B08256.199;19435 B08256.231;20072 B08256.201;20121 B08256.232;20251 B08256.203;23671 B08256.233;23745 B08256.205;24741 B08256.234;25094 B08256.207;26597 B08256.235;28201 B08256.209;28497 B08256.236;28739 B08256.211;32653 B08256.237;32797 B08256.213;24741 B08256.238;25094 B08256.215;26597 B08256.239;28201 B08256.217;28497 B08256.240;28739 B08256.219;32653 B08256.241;32797 B08256.221;34723 B08256.242;34758 B08256.223;35146 B08256.243;35177 B08256.225;35202 B08256.244;35233 B08256.227;35381 B08256.245;35442 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows08416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (80903) 4194304, degreeTerms% "07129 1;07132 -1;17732 -1;19404 -1;19435 -1;20072 -1;23507 -1;23553 -1;23671 -1;23745 -1;22709 -2;26542 -2;26597 -2;28201 -2;32165 -2;32286 -2;32653 -2;32797 -2;30485 -1;34878 -1;35146 -1;35177 -1;35279 -1;35330 -1;35381 -1;35442 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07132 B08256.197;17732 B08256.246;19404 B08256.200;19435 B08256.231;20072 B08256.201;23507 B08256.247;23553 B08256.204;23671 B08256.233;23745 B08256.205;22709 B08256.248;26542 B08256.208;26597 B08256.235;28201 B08256.209;32165 B08256.249;32286 B08256.212;32653 B08256.237;32797 B08256.213;22709 B08256.250;26542 B08256.216;26597 B08256.239;28201 B08256.217;32165 B08256.251;32286 B08256.220;32653 B08256.241;32797 B08256.221;30485 B08256.252;34878 B08256.224;35146 B08256.243;35177 B08256.225;35279 B08256.253;35330 B08256.228;35381 B08256.245;35442 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (44963) 67108864, degreeTerms% "07129 1;07131 -1;19400 -1;19909 -1;20121 -1;20251 -1;23507 -1;23553 -1;23671 -1;23745 -1;27534 -2;27662 -2;28497 -2;28739 -2;32165 -2;32286 -2;32653 -2;32797 -2;34934 -1;34976 -1;35202 -1;35233 -1;35279 -1;35330 -1;35381 -1;35442 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07131 B08256.197;19400 B08256.254;19909 B08256.202;20121 B08256.232;20251 B08256.203;23507 B08256.247;23553 B08256.204;23671 B08256.233;23745 B08256.205;27534 B08256.255;27662 B08256.210;28497 B08256.236;28739 B08256.211;32165 B08256.249;32286 B08256.212;32653 B08256.237;32797 B08256.213;27534 B08256.256;27662 B08256.218;28497 B08256.240;28739 B08256.219;32165 B08256.251;32286 B08256.220;32653 B08256.241;32797 B08256.221;34934 B08256.257;34976 B08256.226;35202 B08256.244;35233 B08256.227;35279 B08256.253;35330 B08256.228;35381 B08256.245;35442 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1831103) 67108864, degreeTerms% "07129 1;07130 -1;21843 -1;24525 -1;24741 -1;25094 -1;22709 -1;26542 -1;26597 -1;28201 -1;27534 -1;27662 -1;28497 -1;28739 -1;32165 -1;32286 -1;32653 -1;32797 -1;28095 -1;34692 -1;34723 -1;34758 -1;30485 -1;34878 -1;35146 -1;35177 -1;34934 -1;34976 -1;35202 -1;35233 -1;35279 -1;35330 -1;35381 -1;35442 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07130 B08256.258;21843 B08256.259;24525 B08256.206;24741 B08256.234;25094 B08256.207;22709 B08256.248;26542 B08256.208;26597 B08256.235;28201 B08256.209;27534 B08256.255;27662 B08256.210;28497 B08256.236;28739 B08256.211;32165 B08256.249;32286 B08256.212;32653 B08256.237;32797 B08256.213;28095 B08256.260;34692 B08256.267;34723 B08256.242;34758 B08256.223;30485 B08256.252;34878 B08256.224;35146 B08256.243;35177 B08256.225;34934 B08256.257;34976 B08256.226;35202 B08256.244;35233 B08256.227;35279 B08256.253;35330 B08256.228;35381 B08256.245;35442 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1831103) 67108864, degreeTerms% "07129 1;07130 -1;21843 -1;24525 -1;24741 -1;25094 -1;22709 -1;26542 -1;26597 -1;28201 -1;27534 -1;27662 -1;28497 -1;28739 -1;32165 -1;32286 -1;32653 -1;32797 -1;28095 -1;34692 -1;34723 -1;34758 -1;30485 -1;34878 -1;35146 -1;35177 -1;34934 -1;34976 -1;35202 -1;35233 -1;35279 -1;35330 -1;35381 -1;35442 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1717151) 67108864, degreeTerms% "01558 1;01573 -1;04163 -1;04407 -1;07340 -1;07958 -1;05713 -1;06876 -1;10119 -1;10801 -1;05753 -1;06917 -1;10146 -1;10833 -1;08495 -1;09414 -1;11354 -1;11694 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01573 B08256.159;04163 B08256.261;04407 B08256.167;05713 B08256.274;06876 B08256.169;05753 B08256.275;06917 B08256.171;08495 B08256.265;09414 B08256.173;07340 B08256.262;07958 B08256.175;10119 B08256.176;10801 B08256.177;10146 B08256.276;10833 B08256.277;11354 B08256.180;11694 B08256.181"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1709121) 67108864, degreeTerms% "01558 1;01568 -1;04286 -1;04407 -1;07657 -1;07958 -1;06474 -1;06876 -1;10483 -1;10801 -1;06516 -1;06917 -1;10539 -1;10833 -1;09231 -1;09414 -1;11539 -1;11694 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01568 B08256.159;04286 B08256.182;04407 B08256.167;06474 B08256.183;06876 B08256.169;06516 B08256.184;06917 B08256.171;09231 B08256.185;09414 B08256.173;07657 B08256.186;07958 B08256.175;10483 B08256.187;10801 B08256.177;10539 B08256.188;10833 B08256.277;11539 B08256.189;11694 B08256.181"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-70699) 67108864, degreeTerms% "01558 1;01559 -1;07139 -1;07340 -1;07657 -1;07958 -1;09864 -1;10119 -1;10483 -1;10801 -1;09913 -1;10146 -1;10539 -1;10833 -1;11129 -1;11354 -1;11539 -1;11694 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01559 B08256.159;07139 B08256.190;07340 B08256.262;07657 B08256.186;07958 B08256.175;09864 B08256.191;10119 B08256.176;10483 B08256.187;10801 B08256.177;09913 B08256.192;10146 B08256.276;10539 B08256.188;10833 B08256.277;11129 B08256.193;11354 B08256.180;11539 B08256.189;11694 B08256.181"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-165095) 33554432, degreeTerms% "01558 1;01564 -1;05235 -1;05713 -1;06474 -1;06876 -1;09864 -1;10119 -1;10483 -1;10801 -1;08358 -1;08495 -1;09231 -1;09414 -1;11129 -1;11354 -1;11539 -1;11694 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01564 B08256.159;05235 B08256.195;05713 B08256.274;06474 B08256.183;06876 B08256.169;08358 B08256.196;08495 B08256.265;09231 B08256.185;09414 B08256.173;09864 B08256.191;10119 B08256.176;10483 B08256.187;10801 B08256.177;11129 B08256.193;11354 B08256.180;11539 B08256.189;11694 B08256.181"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-158437) 67108864, degreeTerms% "01558 1;01561 -1;05312 -1;05753 -1;06516 -1;06917 -1;09913 -1;10146 -1;10539 -1;10833 -1;08358 -1;08495 -1;09231 -1;09414 -1;11129 -1;11354 -1;11539 -1;11694 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01561 B08256.159;05312 B08256.266;05753 B08256.275;06516 B08256.184;06917 B08256.171;08358 B08256.196;08495 B08256.265;09231 B08256.185;09414 B08256.173;09913 B08256.192;10146 B08256.276;10539 B08256.188;10833 B08256.277;11129 B08256.193;11354 B08256.180;11539 B08256.189;11694 B08256.181"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2284707) 33554432, degreeTerms% "07135 1;07141 -1;16798 -1;17471 -1;19408 -1;20074 -1;19911 -1;20252 -1;23555 -1;23746 -1;24518 -1;25095 -1;26546 -1;28203 -1;27655 -1;28731 -1;32287 -1;32798 -1;24526 -1;25096 -1;26548 -1;28204 -1;27663 -1;28740 -1;32288 -1;32799 -1;34687 -1;34759 -1;34879 -1;35178 -1;34977 -1;35234 -1;35331 -1;35443 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07141 B08256.197;16798 B08256.198;17471 B08256.199;19408 B08256.200;20074 B08256.201;19911 B08256.202;20252 B08256.203;23555 B08256.204;23746 B08256.205;24518 B08256.278;25095 B08256.207;26546 B08256.208;28203 B08256.209;27655 B08256.210;28731 B08256.211;32287 B08256.212;32798 B08256.213;24526 B08256.279;25096 B08256.215;26548 B08256.216;28204 B08256.217;27663 B08256.218;28740 B08256.219;32288 B08256.220;32799 B08256.221;34687 B08256.267;34759 B08256.223;34879 B08256.224;35178 B08256.225;34977 B08256.226;35234 B08256.227;35331 B08256.228;35443 B08256.229"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-384425) 67108864, degreeTerms% "07135 1;07140 -1;17050 -1;17471 -1;19441 -1;20074 -1;20122 -1;20252 -1;23672 -1;23746 -1;24742 -1;25095 -1;26604 -1;28203 -1;28489 -1;28731 -1;32654 -1;32798 -1;24743 -1;25096 -1;26605 -1;28204 -1;28498 -1;28740 -1;32655 -1;32799 -1;34724 -1;34759 -1;35147 -1;35178 -1;35203 -1;35234 -1;35382 -1;35443 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07140 B08256.197;17050 B08256.230;17471 B08256.199;19441 B08256.231;20074 B08256.201;20122 B08256.232;20252 B08256.203;23672 B08256.233;23746 B08256.205;24742 B08256.234;25095 B08256.207;26604 B08256.235;28203 B08256.209;28489 B08256.236;28731 B08256.211;32654 B08256.237;32798 B08256.213;24743 B08256.238;25096 B08256.215;26605 B08256.239;28204 B08256.217;28498 B08256.240;28740 B08256.219;32655 B08256.241;32799 B08256.221;34724 B08256.242;34759 B08256.223;35147 B08256.243;35178 B08256.225;35203 B08256.244;35234 B08256.227;35382 B08256.245;35443 B08256.229"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1452241) 67108864, degreeTerms% "07135 1;07139 -1;17735 -1;19408 -1;19441 -1;20074 -1;23508 -1;23555 -1;23672 -1;23746 -1;22712 -1;26546 -1;26604 -1;28203 -1;32166 -1;32287 -1;32654 -1;32798 -1;22716 -1;26548 -1;26605 -1;28204 -1;32167 -1;32288 -1;32655 -1;32799 -1;30488 -1;34879 -1;35147 -1;35178 -1;35280 -1;35331 -1;35382 -1;35443 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07139 B08256.197;17735 B08256.246;19408 B08256.200;19441 B08256.231;20074 B08256.201;23508 B08256.247;23555 B08256.204;23672 B08256.233;23746 B08256.205;22712 B08256.248;26546 B08256.208;26604 B08256.235;28203 B08256.209;32166 B08256.249;32287 B08256.212;32654 B08256.237;32798 B08256.213;22716 B08256.250;26548 B08256.216;26605 B08256.239;28204 B08256.217;32167 B08256.251;32288 B08256.220;32655 B08256.241;32799 B08256.221;30488 B08256.252;34879 B08256.224;35147 B08256.243;35178 B08256.225;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-568857) 8388608, degreeTerms% "07135 1;07138 -1;19397 -1;19911 -1;20122 -1;20252 -1;23508 -1;23555 -1;23672 -1;23746 -1;27521 -1;27655 -1;28489 -1;28731 -1;32166 -1;32287 -1;32654 -1;32798 -1;27528 -1;27663 -1;28498 -1;28740 -1;32167 -1;32288 -1;32655 -1;32799 -1;34935 -1;34977 -1;35203 -1;35234 -1;35280 -1;35331 -1;35382 -1;35443 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07138 B08256.197;19397 B08256.254;19911 B08256.202;20122 B08256.232;20252 B08256.203;23508 B08256.247;23555 B08256.204;23672 B08256.233;23746 B08256.205;27521 B08256.255;27655 B08256.210;28489 B08256.236;28731 B08256.211;32166 B08256.249;32287 B08256.212;32654 B08256.237;32798 B08256.213;27528 B08256.256;27663 B08256.218;28498 B08256.240;28740 B08256.219;32167 B08256.251;32288 B08256.220;32655 B08256.241;32799 B08256.221;34935 B08256.257;34977 B08256.226;35203 B08256.244;35234 B08256.227;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1500579) 33554432, degreeTerms% "07135 1;07137 -1;21825 -1;24518 -1;24742 -1;25095 -1;22712 -1;26546 -1;26604 -1;28203 -1;27521 -1;27655 -1;28489 -1;28731 -1;32166 -1;32287 -1;32654 -1;32798 -1;28080 -1;34687 -1;34724 -1;34759 -1;30488 -1;34879 -1;35147 -1;35178 -1;34935 -1;34977 -1;35203 -1;35234 -1;35280 -1;35331 -1;35382 -1;35443 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07137 B08256.197;21825 B08256.259;24518 B08256.278;24742 B08256.234;25095 B08256.207;22712 B08256.248;26546 B08256.208;26604 B08256.235;28203 B08256.209;27521 B08256.255;27655 B08256.210;28489 B08256.236;28731 B08256.211;32166 B08256.249;32287 B08256.212;32654 B08256.237;32798 B08256.213;28080 B08256.260;34687 B08256.267;34724 B08256.242;34759 B08256.223;30488 B08256.252;34879 B08256.224;35147 B08256.243;35178 B08256.225;34935 B08256.257;34977 B08256.226;35203 B08256.244;35234 B08256.227;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-283155) 16777216, degreeTerms% "07135 1;07136 -1;21846 -1;24526 -1;24743 -1;25096 -1;22716 -1;26548 -1;26605 -1;28204 -1;27528 -1;27663 -1;28498 -1;28740 -1;32167 -1;32288 -1;32655 -1;32799 -1;28080 -1;34687 -1;34724 -1;34759 -1;30488 -1;34879 -1;35147 -1;35178 -1;34935 -1;34977 -1;35203 -1;35234 -1;35280 -1;35331 -1;35382 -1;35443 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07136 B08256.197;21846 B08256.268;24526 B08256.279;24743 B08256.238;25096 B08256.215;22716 B08256.250;26548 B08256.216;26605 B08256.239;28204 B08256.217;27528 B08256.256;27663 B08256.218;28498 B08256.240;28740 B08256.219;32167 B08256.251;32288 B08256.220;32655 B08256.241;32799 B08256.221;28080 B08256.260;34687 B08256.267;34724 B08256.242;34759 B08256.223;30488 B08256.252;34879 B08256.224;35147 B08256.243;35178 B08256.225;34935 B08256.257;34977 B08256.226;35203 B08256.244;35234 B08256.227;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-708101) 67108864, degreeTerms% "01637 1;01652 -1;04193 -1;04431 -1;07347 -1;07971 -1;05786 -1;06948 -1;10152 -1;10846 -1;05791 -1;06955 -1;10159 -1;10853 -1;08519 -1;09450 -1;11415 -1;11744 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01652 B08256.159;04193 B08256.261;04431 B08256.167;05786 B08256.168;06948 B08256.169;05791 B08256.170;06955 B08256.171;08519 B08256.265;09450 B08256.173;07347 B08256.262;07971 B08256.175;10152 B08256.176;10846 B08256.177;10159 B08256.178;10853 B08256.179;11415 B08256.180;11744 B08256.181"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08432
end
