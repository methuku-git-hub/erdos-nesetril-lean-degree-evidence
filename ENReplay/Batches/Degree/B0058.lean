module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R000
public import ENReplay.DegreeTransfer.R001
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-369031) 16777216, degreeTerms% "00700 1;00705 -1;02333 -1;03407 -1;03295 -1;03659 -1;03448 -1;03744 -1;03670 -1;03773 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00705 P001.0480;02333 P003.1012;03295 P000.0174;03407 P003.1013;03659 P000.0272;03448 P003.1014;03670 P003.1015;03744 P003.1016;03773 P003.1017"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2651513) 67108864, degreeTerms% "00700 1;00701 -1;02409 -1;03463 -1;03361 -1;03679 -1;03448 -1;03744 -1;03670 -1;03773 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00701 P001.0480;02409 P003.1056;03361 P003.1020;03448 P003.1014;03670 P003.1015;03463 P003.1023;03679 P003.1021;03744 P003.1016;03773 P003.1017"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1030363) 67108864, degreeTerms% "02339 1;02344 -1;04663 -1;06842 -1;06888 -1;09387 -1;06909 -1;09394 -1;09431 -1;12255 -1;12491 -1;13226 -1;13273 -1;14156 -1;13287 -1;14163 -1;14208 -1;14459 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02344 P003.1018;04663 P003.1024;06842 P003.1025;06888 P003.1026;09387 P003.1027;06909 P003.1028;09394 P003.1029;09431 P003.1030;12255 P003.1031;12491 P003.1032;13226 P003.1033;13273 P003.1034;14156 P003.1035;13287 P003.1036;14163 P003.1037;14208 P003.1038;14459 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-106203) 67108864, degreeTerms% "02339 1;02343 -1;05893 -1;06842 -1;08941 -1;09387 -1;08948 -1;09394 -1;12161 -1;12255 -1;13038 -1;13226 -1;13880 -1;14156 -1;13887 -1;14163 -1;14367 -1;14459 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02343 P003.1018;05893 P003.1060;06842 P003.1025;08941 P003.1041;09387 P003.1027;08948 P003.1042;09394 P003.1029;12161 P003.1043;12255 P003.1031;13038 P003.1044;13226 P003.1033;13880 P003.1045;14156 P003.1035;13887 P003.1046;14163 P003.1037;14367 P003.1047;14459 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (43137) 33554432, degreeTerms% "02339 1;02342 -1;05929 -1;06888 -1;08941 -1;09387 -1;08994 -1;09431 -1;12161 -1;12255 -1;13093 -1;13273 -1;13880 -1;14156 -1;13932 -1;14208 -1;14367 -1;14459 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02342 P003.1018;05929 P003.1072;06888 P003.1026;08941 P003.1041;09387 P003.1027;08994 P003.1050;09431 P003.1030;12161 P003.1043;12255 P003.1031;13093 P003.1061;13273 P003.1034;13880 P003.1045;14156 P003.1035;13932 P003.1052;14208 P003.1038;14367 P003.1047;14459 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-57721) 33554432, degreeTerms% "02339 1;02341 -1;05947 -1;06909 -1;08948 -1;09394 -1;08994 -1;09431 -1;12161 -1;12255 -1;13104 -1;13287 -1;13887 -1;14163 -1;13932 -1;14208 -1;14367 -1;14459 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02341 P003.1018;05947 P003.1059;06909 P003.1028;08948 P003.1042;09394 P003.1029;08994 P003.1050;09431 P003.1030;12161 P003.1043;12255 P003.1031;13104 P003.1054;13287 P003.1036;13887 P003.1046;14163 P003.1037;13932 P003.1052;14208 P003.1038;14367 P003.1047;14459 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-839467) 67108864, degreeTerms% "02339 1;02340 -1;11999 -1;12491 -1;13038 -1;13226 -1;13093 -1;13273 -1;13880 -1;14156 -1;13104 -1;13287 -1;13887 -1;14163 -1;13932 -1;14208 -1;14367 -1;14459 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02340 P003.1018;11999 P003.1053;12491 P003.1032;13038 P003.1044;13226 P003.1033;13093 P003.1061;13273 P003.1034;13880 P003.1045;14156 P003.1035;13104 P003.1054;13287 P003.1036;13887 P003.1046;14163 P003.1037;13932 P003.1052;14208 P003.1038;14367 P003.1047;14459 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1129) 8388608, degreeTerms% "04658 1;04663 -1;16169 -1;16645 -1;16652 -1;17899 -1;16655 -1;17900 -1;17906 -1;21613 -1;21743 -2;22450 -2;22458 -2;23135 -2;22460 -2;23136 -2;23144 -2;23462 -2;23599 -1;23884 -1;23891 -1;24068 -1;23893 -1;24069 -1;24076 -1;24123 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04663 P003.1024;16169 R000.0309;16645 R000.0310;16652 R000.0311;17899 R000.0312;16655 R000.0313;17900 R000.0314;17906 R000.0315;21613 R000.0316;21743 R000.0317;22450 R000.0318;22458 R000.0319;23135 R001.0320;22460 R001.0321;23136 R001.0322;23144 R001.0323;23462 R001.0324;21743 R001.0325;22450 R001.0326;22458 R001.0327;23135 R001.0328;22460 R001.0329;23136 R001.0330;23144 R001.0331;23462 R001.0332;23599 R001.0333;23884 R001.0334;23891 R001.0335;24068 R001.0336;23893 R001.0337;24069 R001.0338;24076 R001.0339;24123 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (385541) 67108864, degreeTerms% "04658 1;04662 -1;16488 -1;16645 -1;17827 -1;17899 -1;17828 -1;17900 -1;21596 -1;21613 -1;22402 -2;22450 -2;23084 -2;23135 -2;23085 -2;23136 -2;23428 -2;23462 -2;23842 -1;23884 -1;24023 -1;24068 -1;24024 -1;24069 -1;24104 -1;24123 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04662 P003.1024;16488 R001.0341;16645 R000.0310;17827 R001.0342;17899 R000.0312;17828 R001.0343;17900 R000.0314;21596 R001.0344;21613 R000.0316;22402 R001.0345;22450 R000.0318;23084 R001.0346;23135 R001.0320;23085 R001.0347;23136 R001.0322;23428 R001.0348;23462 R001.0324;22402 R001.0349;22450 R001.0326;23084 R001.0350;23135 R001.0328;23085 R001.0351;23136 R001.0330;23428 R001.0352;23462 R001.0332;23842 R001.0353;23884 R001.0334;24023 R001.0354;24068 R001.0336;24024 R001.0355;24069 R001.0338;24104 R001.0356;24123 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-705499) 67108864, degreeTerms% "04658 1;04661 -1;16494 -1;16652 -1;17827 -1;17899 -1;17835 -1;17906 -1;21596 -1;21613 -1;22410 -2;22458 -2;23084 -2;23135 -2;23093 -2;23144 -2;23428 -2;23462 -2;23849 -1;23891 -1;24023 -1;24068 -1;24031 -1;24076 -1;24104 -1;24123 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04661 P003.1024;16494 R001.0358;16652 R000.0311;17827 R001.0342;17899 R000.0312;17835 R001.0359;17906 R000.0315;21596 R001.0344;21613 R000.0316;22410 R001.0360;22458 R000.0319;23084 R001.0346;23135 R001.0320;23093 R001.0361;23144 R001.0323;23428 R001.0348;23462 R001.0324;22410 R001.0362;22458 R001.0327;23084 R001.0350;23135 R001.0328;23093 R001.0363;23144 R001.0331;23428 R001.0352;23462 R001.0332;23849 R001.0364;23891 R001.0335;24023 R001.0354;24068 R001.0336;24031 R001.0365;24076 R001.0339;24104 R001.0356;24123 R001.0340"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (6179) 1048576, degreeTerms% "04658 1;04660 -1;16497 -1;16655 -1;17828 -1;17900 -1;17835 -1;17906 -1;21596 -1;21613 -1;22412 -2;22460 -2;23085 -2;23136 -2;23093 -2;23144 -2;23428 -2;23462 -2;23851 -1;23893 -1;24024 -1;24069 -1;24031 -1;24076 -1;24104 -1;24123 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04660 P003.1024;16497 R001.0372;16655 R000.0313;17828 R001.0343;17900 R000.0314;17835 R001.0359;17906 R000.0315;21596 R001.0344;21613 R000.0316;22412 R001.0368;22460 R001.0321;23085 R001.0347;23136 R001.0322;23093 R001.0361;23144 R001.0323;23428 R001.0348;23462 R001.0324;22412 R001.0373;22460 R001.0329;23085 R001.0351;23136 R001.0330;23093 R001.0363;23144 R001.0331;23428 R001.0352;23462 R001.0332;23851 R001.0370;23893 R001.0337;24024 R001.0355;24069 R001.0338;24031 R001.0365;24076 R001.0339;24104 R001.0356;24123 R001.0340"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4925) 2097152, degreeTerms% "04658 1;04659 -1;21676 -1;21743 -1;22402 -1;22450 -1;22410 -1;22458 -1;23084 -1;23135 -1;22412 -1;22460 -1;23085 -1;23136 -1;23093 -1;23144 -1;23428 -1;23462 -1;23578 -1;23599 -1;23842 -1;23884 -1;23849 -1;23891 -1;24023 -1;24068 -1;23851 -1;23893 -1;24024 -1;24069 -1;24031 -1;24076 -1;24104 -1;24123 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04659 R001.0366;21676 R001.0367;21743 R000.0317;22402 R001.0345;22450 R000.0318;22410 R001.0360;22458 R000.0319;23084 R001.0346;23135 R001.0320;22412 R001.0368;22460 R001.0321;23085 R001.0347;23136 R001.0322;23093 R001.0361;23144 R001.0323;23428 R001.0348;23462 R001.0324;23578 R001.0369;23599 R001.0333;23842 R001.0353;23884 R001.0334;23849 R001.0364;23891 R001.0335;24023 R001.0354;24068 R001.0336;23851 R001.0370;23893 R001.0337;24024 R001.0355;24069 R001.0338;24031 R001.0365;24076 R001.0339;24104 R001.0356;24123 R001.0340"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-4925) 2097152, degreeTerms% "04658 1;04659 -1;21676 -1;21743 -1;22402 -1;22450 -1;22410 -1;22458 -1;23084 -1;23135 -1;22412 -1;22460 -1;23085 -1;23136 -1;23093 -1;23144 -1;23428 -1;23462 -1;23578 -1;23599 -1;23842 -1;23884 -1;23849 -1;23891 -1;24023 -1;24068 -1;23851 -1;23893 -1;24024 -1;24069 -1;24031 -1;24076 -1;24104 -1;24123 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-24895) 16777216, degreeTerms% "00719 1;00720 -1;02360 -1;03333 -1;03420 -2;03700 -2;03695 -1;03784 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00720 P001.0480;02360 P003.1062;03420 P003.1020;03420 P003.1014;03695 P003.1015;03333 P003.1023;03700 P003.1063;03700 P003.1064;03784 P003.1017"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-705791) 16777216, degreeTerms% "00719 1;00722 -1;02355 -1;03333 -1;03414 -2;03700 -2;03691 -1;03784 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00722 P001.0480;02355 P003.1065;03414 P003.1019;03414 P003.1013;03691 P000.0272;03333 P003.1023;03700 P003.1063;03700 P003.1064;03784 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (234045) 16777216, degreeTerms% "00719 1;00724 -1;02350 -1;03420 -1;03414 -1;03700 -1;03328 -1;03695 -1;03691 -1;03784 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00724 P003.1066;02350 P003.1018;03328 P000.0174;03414 P003.1019;03691 P000.0272;03420 P003.1020;03695 P003.1015;03700 P003.1063;03784 P003.1017"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (234045) 16777216, degreeTerms% "00719 1;00724 -1;02350 -1;03420 -1;03414 -1;03700 -1;03328 -1;03695 -1;03691 -1;03784 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00724 P003.1066;02350 P003.1018;03328 P000.0174;03414 P003.1019;03691 P000.0272;03420 P003.1020;03695 P003.1015;03700 P003.1063;03784 P003.1017"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-46657) 4194304, degreeTerms% "02356 1;02360 -1;04668 -1;06854 -1;06895 -2;09401 -2;09424 -1;12261 -1;12496 -1;13232 -1;13280 -2;14170 -2;14201 -1;14465 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02360 P003.1018;04668 P003.1024;06854 P003.1025;06895 P003.1026;09401 P003.1027;06895 P003.1028;09401 P003.1029;09424 P003.1030;12261 P003.1031;12496 P003.1032;13232 P003.1033;13280 P003.1034;14170 P003.1035;13280 P003.1036;14170 P003.1037;14201 P003.1038;14465 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-244339) 16777216, degreeTerms% "02356 1;02359 -1;05904 -1;06854 -1;08962 -2;09401 -2;12173 -1;12261 -1;13054 -1;13232 -1;13894 -2;14170 -2;14373 -1;14465 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02359 P003.1018;05904 P003.1060;06854 P003.1025;08962 P003.1041;09401 P003.1027;08962 P003.1042;09401 P003.1029;12173 P003.1043;12261 P003.1031;13054 P003.1044;13232 P003.1033;13894 P003.1045;14170 P003.1035;13894 P003.1046;14170 P003.1037;14373 P003.1047;14465 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-436211) 33554432, degreeTerms% "02356 1;02358 -1;05933 -1;06895 -1;08962 -1;09401 -1;08987 -1;09424 -1;12173 -1;12261 -1;13097 -1;13280 -1;13894 -1;14170 -1;13925 -1;14201 -1;14373 -1;14465 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02358 P003.1048;05933 R001.0375;06895 P003.1026;08962 P003.1041;09401 P003.1027;08987 P003.1050;09424 P003.1030;12173 P003.1043;12261 P003.1031;13097 P003.1067;13280 P003.1034;13894 P003.1045;14170 P003.1035;13925 P003.1052;14201 P003.1038;14373 P003.1047;14465 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-436211) 33554432, degreeTerms% "02356 1;02358 -1;05933 -1;06895 -1;08962 -1;09401 -1;08987 -1;09424 -1;12173 -1;12261 -1;13097 -1;13280 -1;13894 -1;14170 -1;13925 -1;14201 -1;14373 -1;14465 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-375567) 67108864, degreeTerms% "02356 1;02357 -1;12005 -1;12496 -1;13054 -1;13232 -1;13097 -2;13280 -2;13894 -2;14170 -2;13925 -1;14201 -1;14373 -1;14465 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02357 P003.1018;12005 P003.1053;12496 P003.1032;13054 P003.1044;13232 P003.1033;13097 P003.1067;13280 P003.1034;13894 P003.1045;14170 P003.1035;13097 P003.1068;13280 P003.1036;13894 P003.1046;14170 P003.1037;13925 P003.1052;14201 P003.1038;14373 P003.1047;14465 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-121751) 67108864, degreeTerms% "04664 1;04668 -1;16170 -1;16647 -1;16653 -2;17901 -2;17905 -1;21614 -1;21744 -2;22451 -2;22459 -4;23137 -4;23143 -2;23463 -2;23600 -1;23885 -1;23892 -2;24070 -2;24075 -1;24124 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04668 P003.1024;16170 R000.0309;16647 R000.0310;16653 R000.0311;17901 R000.0312;16653 R000.0313;17901 R000.0314;17905 R000.0315;21614 R000.0316;21744 R000.0317;22451 R000.0318;22459 R000.0319;23137 R001.0320;22459 R001.0321;23137 R001.0322;23143 R001.0323;23463 R001.0324;21744 R001.0325;22451 R001.0326;22459 R001.0327;23137 R001.0328;22459 R001.0329;23137 R001.0330;23143 R001.0331;23463 R001.0332;23600 R001.0333;23885 R001.0334;23892 R001.0335;24070 R001.0336;23892 R001.0337;24070 R001.0338;24075 R001.0339;24124 R001.0340"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (35917) 33554432, degreeTerms% "04664 1;04667 -1;16490 -1;16647 -1;17830 -2;17901 -2;21598 -1;21614 -1;22403 -2;22451 -2;23086 -4;23137 -4;23429 -2;23463 -2;23843 -1;23885 -1;24025 -2;24070 -2;24105 -1;24124 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04667 P003.1024;16490 R001.0341;16647 R000.0310;17830 R001.0342;17901 R000.0312;17830 R001.0343;17901 R000.0314;21598 R001.0344;21614 R000.0316;22403 R001.0345;22451 R000.0318;23086 R001.0346;23137 R001.0320;23086 R001.0347;23137 R001.0322;23429 R001.0348;23463 R001.0324;22403 R001.0349;22451 R001.0326;23086 R001.0350;23137 R001.0328;23086 R001.0351;23137 R001.0330;23429 R001.0352;23463 R001.0332;23843 R001.0353;23885 R001.0334;24025 R001.0354;24070 R001.0336;24025 R001.0355;24070 R001.0338;24105 R001.0356;24124 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7143) 8388608, degreeTerms% "04664 1;04666 -1;16495 -1;16653 -1;17830 -1;17901 -1;17834 -1;17905 -1;21598 -1;21614 -1;22411 -2;22459 -2;23086 -2;23137 -2;23092 -2;23143 -2;23429 -2;23463 -2;23850 -1;23892 -1;24025 -1;24070 -1;24030 -1;24075 -1;24105 -1;24124 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04666 R001.0357;16495 R001.0358;16653 R000.0311;17830 R001.0342;17901 R000.0312;17834 R001.0359;17905 R000.0315;21598 R001.0344;21614 R000.0316;22411 R001.0360;22459 R000.0319;23086 R001.0346;23137 R001.0320;23092 R001.0361;23143 R001.0323;23429 R001.0348;23463 R001.0324;22411 R001.0362;22459 R001.0327;23086 R001.0350;23137 R001.0328;23092 R001.0363;23143 R001.0331;23429 R001.0352;23463 R001.0332;23850 R001.0364;23892 R001.0335;24025 R001.0354;24070 R001.0336;24030 R001.0365;24075 R001.0339;24105 R001.0356;24124 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-7143) 8388608, degreeTerms% "04664 1;04666 -1;16495 -1;16653 -1;17830 -1;17901 -1;17834 -1;17905 -1;21598 -1;21614 -1;22411 -2;22459 -2;23086 -2;23137 -2;23092 -2;23143 -2;23429 -2;23463 -2;23850 -1;23892 -1;24025 -1;24070 -1;24030 -1;24075 -1;24105 -1;24124 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-111543) 16777216, degreeTerms% "04664 1;04665 -1;21677 -1;21744 -1;22403 -1;22451 -1;22411 -2;22459 -2;23086 -2;23137 -2;23092 -1;23143 -1;23429 -1;23463 -1;23579 -1;23600 -1;23843 -1;23885 -1;23850 -2;23892 -2;24025 -2;24070 -2;24030 -1;24075 -1;24105 -1;24124 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04665 R001.0366;21677 R001.0367;21744 R000.0317;22403 R001.0345;22451 R000.0318;22411 R001.0360;22459 R000.0319;23086 R001.0346;23137 R001.0320;22411 R001.0368;22459 R001.0321;23086 R001.0347;23137 R001.0322;23092 R001.0361;23143 R001.0323;23429 R001.0348;23463 R001.0324;23579 R001.0369;23600 R001.0333;23843 R001.0353;23885 R001.0334;23850 R001.0364;23892 R001.0335;24025 R001.0354;24070 R001.0336;23850 R001.0370;23892 R001.0337;24025 R001.0355;24070 R001.0338;24030 R001.0365;24075 R001.0339;24105 R001.0356;24124 R001.0340"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-111543) 16777216, degreeTerms% "04664 1;04665 -1;21677 -1;21744 -1;22403 -1;22451 -1;22411 -2;22459 -2;23086 -2;23137 -2;23092 -1;23143 -1;23429 -1;23463 -1;23579 -1;23600 -1;23843 -1;23885 -1;23850 -2;23892 -2;24025 -2;24070 -2;24030 -1;24075 -1;24105 -1;24124 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02368 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2705313) 67108864, degreeTerms% "02368 1;02371 -1;04673 -1;06946 -3;09443 -3;12265 -1;12449 -1;13293 -3;14214 -3;14470 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02371 P003.1018;04673 P003.1024;06946 P003.1025;06946 P003.1026;09443 P003.1027;06946 P003.1028;09443 P003.1029;09443 P003.1030;12265 P003.1031;12449 P003.1032;13293 P003.1033;13293 P003.1034;14214 P003.1035;13293 P003.1036;14214 P003.1037;14214 P003.1038;14470 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02368 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-400439) 33554432, degreeTerms% "02368 1;02370 -1;05953 -1;06946 -1;09007 -2;09443 -2;12185 -1;12265 -1;13110 -1;13293 -1;13938 -2;14214 -2;14378 -1;14470 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02370 P003.1069;05953 P003.1040;06946 P003.1025;09007 P003.1041;09443 P003.1027;09007 P003.1042;09443 P003.1029;12185 P003.1043;12265 P003.1031;13110 P003.1058;13293 P003.1033;13938 P003.1045;14214 P003.1035;13938 P003.1046;14214 P003.1037;14378 P003.1047;14470 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-400439) 33554432, degreeTerms% "02368 1;02370 -1;05953 -1;06946 -1;09007 -2;09443 -2;12185 -1;12265 -1;13110 -1;13293 -1;13938 -2;14214 -2;14378 -1;14470 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-400439) 33554432, degreeTerms% "02368 1;02370 -1;05953 -1;06946 -1;09007 -2;09443 -2;12185 -1;12265 -1;13110 -1;13293 -1;13938 -2;14214 -2;14378 -1;14470 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows03728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02368 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1015245) 67108864, degreeTerms% "02368 1;02369 -1;11946 -1;12449 -1;13110 -3;13293 -3;13938 -3;14214 -3;14378 -1;14470 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02369 P003.1018;11946 P003.1053;12449 P003.1032;13110 P003.1058;13293 P003.1033;13110 P003.1051;13293 P003.1034;13938 P003.1045;14214 P003.1035;13110 P003.1054;13293 P003.1036;13938 P003.1046;14214 P003.1037;13938 P003.1052;14214 P003.1038;14378 P003.1047;14470 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4579387) 67108864, degreeTerms% "04669 1;04673 -1;16171 -1;16661 -3;17908 -3;21615 -1;21733 -1;22461 -3;23145 -3;23464 -1;21745 -1;22467 -3;23151 -3;23469 -1;23601 -1;23894 -3;24077 -3;24125 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04673 P003.1024;16171 R000.0309;16661 R000.0310;16661 R000.0311;17908 R000.0312;16661 R000.0313;17908 R000.0314;17908 R000.0315;21615 R000.0316;21733 R000.0317;22461 R000.0318;22461 R000.0319;23145 R001.0320;22461 R001.0321;23145 R001.0322;23145 R001.0323;23464 R001.0324;21745 R001.0325;22467 R001.0326;22467 R001.0327;23151 R001.0328;22467 R001.0329;23151 R001.0330;23151 R001.0331;23469 R001.0332;23601 R001.0333;23894 R001.0334;23894 R001.0335;24077 R001.0336;23894 R001.0337;24077 R001.0338;24077 R001.0339;24125 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (203019) 33554432, degreeTerms% "04669 1;04672 -1;16498 -1;16661 -1;17837 -2;17908 -2;21600 -1;21615 -1;22413 -1;22461 -1;23094 -2;23145 -2;23430 -1;23464 -1;22419 -1;22467 -1;23100 -2;23151 -2;23435 -1;23469 -1;23852 -1;23894 -1;24032 -2;24077 -2;24106 -1;24125 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04672 R001.0376;16498 R001.0341;16661 R000.0310;17837 R001.0342;17908 R000.0312;17837 R001.0343;17908 R000.0314;21600 R001.0344;21615 R000.0316;22413 R001.0345;22461 R000.0318;23094 R001.0346;23145 R001.0320;23094 R001.0347;23145 R001.0322;23430 R001.0348;23464 R001.0324;22419 R001.0349;22467 R001.0326;23100 R001.0350;23151 R001.0328;23100 R001.0351;23151 R001.0330;23435 R001.0352;23469 R001.0332;23852 R001.0353;23894 R001.0334;24032 R001.0354;24077 R001.0336;24032 R001.0355;24077 R001.0338;24106 R001.0356;24125 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (203019) 33554432, degreeTerms% "04669 1;04672 -1;16498 -1;16661 -1;17837 -2;17908 -2;21600 -1;21615 -1;22413 -1;22461 -1;23094 -2;23145 -2;23430 -1;23464 -1;22419 -1;22467 -1;23100 -2;23151 -2;23435 -1;23469 -1;23852 -1;23894 -1;24032 -2;24077 -2;24106 -1;24125 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (203019) 33554432, degreeTerms% "04669 1;04672 -1;16498 -1;16661 -1;17837 -2;17908 -2;21600 -1;21615 -1;22413 -1;22461 -1;23094 -2;23145 -2;23430 -1;23464 -1;22419 -1;22467 -1;23100 -2;23151 -2;23435 -1;23469 -1;23852 -1;23894 -1;24032 -2;24077 -2;24106 -1;24125 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-706177) 67108864, degreeTerms% "04669 1;04671 -1;21667 -1;21733 -1;22413 -3;22461 -3;23094 -3;23145 -3;23430 -1;23464 -1;23580 -1;23601 -1;23852 -3;23894 -3;24032 -3;24077 -3;24106 -1;24125 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04671 P003.1024;21667 R001.0367;21733 R000.0317;22413 R001.0345;22461 R000.0318;22413 R001.0360;22461 R000.0319;23094 R001.0346;23145 R001.0320;22413 R001.0368;22461 R001.0321;23094 R001.0347;23145 R001.0322;23094 R001.0361;23145 R001.0323;23430 R001.0348;23464 R001.0324;23580 R001.0369;23601 R001.0333;23852 R001.0353;23894 R001.0334;23852 R001.0364;23894 R001.0335;24032 R001.0354;24077 R001.0336;23852 R001.0370;23894 R001.0337;24032 R001.0355;24077 R001.0338;24032 R001.0365;24077 R001.0339;24106 R001.0356;24125 R001.0340"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-954477) 16777216, degreeTerms% "04669 1;04670 -1;21678 -1;21745 -1;22419 -3;22467 -3;23100 -3;23151 -3;23435 -1;23469 -1;23580 -1;23601 -1;23852 -3;23894 -3;24032 -3;24077 -3;24106 -1;24125 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04670 P003.1024;21678 R001.0374;21745 R001.0325;22419 R001.0349;22467 R001.0326;22419 R001.0362;22467 R001.0327;23100 R001.0350;23151 R001.0328;22419 R001.0373;22467 R001.0329;23100 R001.0351;23151 R001.0330;23100 R001.0363;23151 R001.0331;23435 R001.0352;23469 R001.0332;23580 R001.0369;23601 R001.0333;23852 R001.0353;23894 R001.0334;23852 R001.0364;23894 R001.0335;24032 R001.0354;24077 R001.0336;23852 R001.0370;23894 R001.0337;24032 R001.0355;24077 R001.0338;24032 R001.0365;24077 R001.0339;24106 R001.0356;24125 R001.0340"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04674 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-907137) 67108864, degreeTerms% "04674 1;04677 -1;16172 -1;16662 -3;17909 -3;21616 -1;21736 -2;22462 -6;23146 -6;23465 -2;23602 -1;23895 -3;24078 -3;24126 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04677 P003.1024;16172 R000.0309;16662 R000.0310;16662 R000.0311;17909 R000.0312;16662 R000.0313;17909 R000.0314;17909 R000.0315;21616 R000.0316;21736 R000.0317;22462 R000.0318;22462 R000.0319;23146 R001.0320;22462 R001.0321;23146 R001.0322;23146 R001.0323;23465 R001.0324;21736 R001.0325;22462 R001.0326;22462 R001.0327;23146 R001.0328;22462 R001.0329;23146 R001.0330;23146 R001.0331;23465 R001.0332;23602 R001.0333;23895 R001.0334;23895 R001.0335;24078 R001.0336;23895 R001.0337;24078 R001.0338;24078 R001.0339;24126 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04674 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (42079) 67108864, degreeTerms% "04674 1;04676 -1;16499 -1;16662 -1;17838 -2;17909 -2;21601 -1;21616 -1;22414 -2;22462 -2;23095 -4;23146 -4;23431 -2;23465 -2;23853 -1;23895 -1;24033 -2;24078 -2;24107 -1;24126 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04676 R001.0376;16499 R001.0341;16662 R000.0310;17838 R001.0342;17909 R000.0312;17838 R001.0343;17909 R000.0314;21601 R001.0344;21616 R000.0316;22414 R001.0345;22462 R000.0318;23095 R001.0346;23146 R001.0320;23095 R001.0347;23146 R001.0322;23431 R001.0348;23465 R001.0324;22414 R001.0349;22462 R001.0326;23095 R001.0350;23146 R001.0328;23095 R001.0351;23146 R001.0330;23431 R001.0352;23465 R001.0332;23853 R001.0353;23895 R001.0334;24033 R001.0354;24078 R001.0336;24033 R001.0355;24078 R001.0338;24107 R001.0356;24126 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (42079) 67108864, degreeTerms% "04674 1;04676 -1;16499 -1;16662 -1;17838 -2;17909 -2;21601 -1;21616 -1;22414 -2;22462 -2;23095 -4;23146 -4;23431 -2;23465 -2;23853 -1;23895 -1;24033 -2;24078 -2;24107 -1;24126 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (42079) 67108864, degreeTerms% "04674 1;04676 -1;16499 -1;16662 -1;17838 -2;17909 -2;21601 -1;21616 -1;22414 -2;22462 -2;23095 -4;23146 -4;23431 -2;23465 -2;23853 -1;23895 -1;24033 -2;24078 -2;24107 -1;24126 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04674 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-831219) 67108864, degreeTerms% "04674 1;04675 -1;21669 -1;21736 -1;22414 -3;22462 -3;23095 -3;23146 -3;23431 -1;23465 -1;23581 -1;23602 -1;23853 -3;23895 -3;24033 -3;24078 -3;24107 -1;24126 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04675 R001.0366;21669 R001.0367;21736 R000.0317;22414 R001.0345;22462 R000.0318;22414 R001.0360;22462 R000.0319;23095 R001.0346;23146 R001.0320;22414 R001.0368;22462 R001.0321;23095 R001.0347;23146 R001.0322;23095 R001.0361;23146 R001.0323;23431 R001.0348;23465 R001.0324;23581 R001.0369;23602 R001.0333;23853 R001.0353;23895 R001.0334;23853 R001.0364;23895 R001.0335;24033 R001.0354;24078 R001.0336;23853 R001.0370;23895 R001.0337;24033 R001.0355;24078 R001.0338;24033 R001.0365;24078 R001.0339;24107 R001.0356;24126 R001.0340"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-831219) 67108864, degreeTerms% "04674 1;04675 -1;21669 -1;21736 -1;22414 -3;22462 -3;23095 -3;23146 -3;23431 -1;23465 -1;23581 -1;23602 -1;23853 -3;23895 -3;24033 -3;24078 -3;24107 -1;24126 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-618281) 33554432, degreeTerms% "02383 1;02387 -1;04683 -1;06953 -2;09448 -1;06965 -1;09455 -2;12270 -1;12470 -1;13312 -2;14233 -1;13318 -1;14240 -2;14480 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02387 P003.1018;04683 P003.1024;06953 P003.1025;06953 P003.1026;09448 P003.1027;06965 P003.1028;09455 P003.1029;09455 P003.1030;12270 P003.1031;12470 P003.1032;13312 P003.1033;13312 P003.1034;14233 P003.1035;13318 P003.1036;14240 P003.1037;14240 P003.1038;14480 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1082959) 67108864, degreeTerms% "02383 1;02386 -1;05939 -1;06953 -1;09013 -1;09448 -1;09020 -1;09455 -1;12191 -1;12270 -1;13079 -1;13312 -1;13957 -1;14233 -1;13964 -1;14240 -1;14388 -1;14480 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02386 P003.1057;05939 P003.1060;06953 P003.1025;09013 P003.1041;09448 P003.1027;09020 P003.1042;09455 P003.1029;12191 P003.1043;12270 P003.1031;13079 P003.1044;13312 P003.1033;13957 P003.1045;14233 P003.1035;13964 P003.1046;14240 P003.1037;14388 P003.1047;14480 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1082959) 67108864, degreeTerms% "02383 1;02386 -1;05939 -1;06953 -1;09013 -1;09448 -1;09020 -1;09455 -1;12191 -1;12270 -1;13079 -1;13312 -1;13957 -1;14233 -1;13964 -1;14240 -1;14388 -1;14480 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1639641) 67108864, degreeTerms% "02383 1;02385 -1;05963 -1;06965 -1;09020 -2;09455 -2;12191 -1;12270 -1;13126 -1;13318 -1;13964 -2;14240 -2;14388 -1;14480 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02385 P003.1018;05963 P003.1059;06965 P003.1028;09020 P003.1042;09455 P003.1029;09020 P003.1050;09455 P003.1030;12191 P003.1043;12270 P003.1031;13126 P003.1054;13318 P003.1036;13964 P003.1046;14240 P003.1037;13964 P003.1052;14240 P003.1038;14388 P003.1047;14480 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1014745) 16777216, degreeTerms% "02383 1;02384 -1;11963 -1;12470 -1;13079 -2;13312 -2;13957 -1;14233 -1;13126 -1;13318 -1;13964 -2;14240 -2;14388 -1;14480 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02384 P003.1018;11963 P003.1053;12470 P003.1032;13079 P003.1044;13312 P003.1033;13079 P003.1061;13312 P003.1034;13957 P003.1045;14233 P003.1035;13126 P003.1054;13318 P003.1036;13964 P003.1046;14240 P003.1037;13964 P003.1052;14240 P003.1038;14388 P003.1047;14480 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (477125) 67108864, degreeTerms% "04678 1;04683 -1;16173 -1;16663 -2;17910 -1;16665 -1;17911 -2;21617 -1;21738 -1;22465 -2;23149 -1;22466 -1;23150 -2;23468 -1;21747 -1;22470 -2;23154 -1;22471 -1;23155 -2;23472 -1;23605 -1;23899 -2;24082 -1;23900 -1;24083 -2;24129 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04683 P003.1024;16173 R000.0309;16663 R000.0310;16663 R000.0311;17910 R000.0312;16665 R000.0313;17911 R000.0314;17911 R000.0315;21617 R000.0316;21738 R000.0317;22465 R000.0318;22465 R000.0319;23149 R001.0320;22466 R001.0321;23150 R001.0322;23150 R001.0323;23468 R001.0324;21747 R001.0325;22470 R001.0326;22470 R001.0327;23154 R001.0328;22471 R001.0329;23155 R001.0330;23155 R001.0331;23472 R001.0332;23605 R001.0333;23899 R001.0334;23899 R001.0335;24082 R001.0336;23900 R001.0337;24083 R001.0338;24083 R001.0339;24129 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-24019) 33554432, degreeTerms% "04678 1;04682 -1;16500 -1;16663 -1;17839 -1;17910 -1;17840 -1;17911 -1;21602 -1;21617 -1;22417 -1;22465 -1;23098 -1;23149 -1;23099 -1;23150 -1;23434 -1;23468 -1;22422 -1;22470 -1;23103 -1;23154 -1;23104 -1;23155 -1;23438 -1;23472 -1;23857 -1;23899 -1;24037 -1;24082 -1;24038 -1;24083 -1;24110 -1;24129 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04682 R001.0371;16500 R001.0341;16663 R000.0310;17839 R001.0342;17910 R000.0312;17840 R001.0343;17911 R000.0314;21602 R001.0344;21617 R000.0316;22417 R001.0345;22465 R000.0318;23098 R001.0346;23149 R001.0320;23099 R001.0347;23150 R001.0322;23434 R001.0348;23468 R001.0324;22422 R001.0349;22470 R001.0326;23103 R001.0350;23154 R001.0328;23104 R001.0351;23155 R001.0330;23438 R001.0352;23472 R001.0332;23857 R001.0353;23899 R001.0334;24037 R001.0354;24082 R001.0336;24038 R001.0355;24083 R001.0338;24110 R001.0356;24129 R001.0340"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-24019) 33554432, degreeTerms% "04678 1;04682 -1;16500 -1;16663 -1;17839 -1;17910 -1;17840 -1;17911 -1;21602 -1;21617 -1;22417 -1;22465 -1;23098 -1;23149 -1;23099 -1;23150 -1;23434 -1;23468 -1;22422 -1;22470 -1;23103 -1;23154 -1;23104 -1;23155 -1;23438 -1;23472 -1;23857 -1;23899 -1;24037 -1;24082 -1;24038 -1;24083 -1;24110 -1;24129 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-81383) 16777216, degreeTerms% "04678 1;04681 -1;16502 -1;16665 -1;17840 -2;17911 -2;21602 -1;21617 -1;22418 -1;22466 -1;23099 -2;23150 -2;23434 -1;23468 -1;22423 -1;22471 -1;23104 -2;23155 -2;23438 -1;23472 -1;23858 -1;23900 -1;24038 -2;24083 -2;24110 -1;24129 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04681 P003.1024;16502 R001.0372;16665 R000.0313;17840 R001.0343;17911 R000.0314;17840 R001.0359;17911 R000.0315;21602 R001.0344;21617 R000.0316;22418 R001.0368;22466 R001.0321;23099 R001.0347;23150 R001.0322;23099 R001.0361;23150 R001.0323;23434 R001.0348;23468 R001.0324;22423 R001.0373;22471 R001.0329;23104 R001.0351;23155 R001.0330;23104 R001.0363;23155 R001.0331;23438 R001.0352;23472 R001.0332;23858 R001.0370;23900 R001.0337;24038 R001.0355;24083 R001.0338;24038 R001.0365;24083 R001.0339;24110 R001.0356;24129 R001.0340"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-509203) 33554432, degreeTerms% "04678 1;04680 -1;21671 -1;21738 -1;22417 -2;22465 -2;23098 -1;23149 -1;22418 -1;22466 -1;23099 -2;23150 -2;23434 -1;23468 -1;23584 -1;23605 -1;23857 -2;23899 -2;24037 -1;24082 -1;23858 -1;23900 -1;24038 -2;24083 -2;24110 -1;24129 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04680 P003.1024;21671 R001.0367;21738 R000.0317;22417 R001.0345;22465 R000.0318;22417 R001.0360;22465 R000.0319;23098 R001.0346;23149 R001.0320;22418 R001.0368;22466 R001.0321;23099 R001.0347;23150 R001.0322;23099 R001.0361;23150 R001.0323;23434 R001.0348;23468 R001.0324;23584 R001.0369;23605 R001.0333;23857 R001.0353;23899 R001.0334;23857 R001.0364;23899 R001.0335;24037 R001.0354;24082 R001.0336;23858 R001.0370;23900 R001.0337;24038 R001.0355;24083 R001.0338;24038 R001.0365;24083 R001.0339;24110 R001.0356;24129 R001.0340"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (248487) 67108864, degreeTerms% "04678 1;04679 -1;21680 -1;21747 -1;22422 -2;22470 -2;23103 -1;23154 -1;22423 -1;22471 -1;23104 -2;23155 -2;23438 -1;23472 -1;23584 -1;23605 -1;23857 -2;23899 -2;24037 -1;24082 -1;23858 -1;23900 -1;24038 -2;24083 -2;24110 -1;24129 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04679 P003.1024;21680 R001.0374;21747 R001.0325;22422 R001.0349;22470 R001.0326;22422 R001.0362;22470 R001.0327;23103 R001.0350;23154 R001.0328;22423 R001.0373;22471 R001.0329;23104 R001.0351;23155 R001.0330;23104 R001.0363;23155 R001.0331;23438 R001.0352;23472 R001.0332;23584 R001.0369;23605 R001.0333;23857 R001.0353;23899 R001.0334;23857 R001.0364;23899 R001.0335;24037 R001.0354;24082 R001.0336;23858 R001.0370;23900 R001.0337;24038 R001.0355;24083 R001.0338;24038 R001.0365;24083 R001.0339;24110 R001.0356;24129 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00679 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-558541) 16777216, degreeTerms% "00679 1;00680 -1;02403 -1;03349 -2;03647 -1;03518 -1;03711 -2;03761 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00680 P001.0480;02403 P003.1056;03349 P003.1020;03349 P003.1014;03647 P003.1015;03518 P003.1023;03711 P003.1021;03711 P003.1016;03761 P003.1070"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00679 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-248601) 16777216, degreeTerms% "00679 1;00685 -1;02281 -1;03349 -1;03279 -1;03647 -1;03340 -1;03711 -1;03643 -1;03761 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00685 P003.1066;02281 P003.1018;03279 P000.0174;03340 P003.1019;03643 P000.0281;03349 P003.1020;03647 P003.1015;03711 P003.1021;03761 P003.1070"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-248601) 16777216, degreeTerms% "00679 1;00685 -1;02281 -1;03349 -1;03279 -1;03647 -1;03340 -1;03711 -1;03643 -1;03761 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00679 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8205225) 67108864, degreeTerms% "00679 1;00682 -1;02393 -1;03518 -1;03340 -2;03711 -2;03643 -1;03761 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00682 P001.0480;02393 P003.1022;03340 P003.1019;03340 P003.1013;03643 P000.0281;03518 P003.1023;03711 P003.1021;03711 P003.1016;03761 P003.1070"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-374605) 67108864, degreeTerms% "02399 1;02403 -1;04688 -1;06972 -2;09460 -1;07010 -1;09474 -2;12275 -1;12510 -1;13369 -2;14306 -1;13388 -1;14320 -2;14485 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02403 P003.1018;04688 P003.1024;06972 P003.1025;06972 P003.1026;09460 P003.1027;07010 P003.1028;09474 P003.1029;09474 P003.1030;12275 P003.1031;12510 P003.1032;13369 P003.1033;13369 P003.1034;14306 P003.1035;13388 P003.1036;14320 P003.1037;14320 P003.1038;14485 R001.0377"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-273685) 33554432, degreeTerms% "02399 1;02402 -1;05910 -1;06972 -1;09033 -1;09460 -1;09054 -1;09474 -1;12203 -1;12275 -1;13059 -1;13369 -1;14030 -1;14306 -1;14044 -1;14320 -1;14393 -1;14485 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02402 P003.1057;05910 P003.1060;06972 P003.1025;09033 P003.1041;09460 P003.1027;09054 P003.1042;09474 P003.1029;12203 P003.1043;12275 P003.1031;13059 P003.1044;13369 P003.1033;14030 P003.1045;14306 P003.1035;14044 P003.1046;14320 P003.1037;14393 R001.0378;14485 R001.0377"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-273685) 33554432, degreeTerms% "02399 1;02402 -1;05910 -1;06972 -1;09033 -1;09460 -1;09054 -1;09474 -1;12203 -1;12275 -1;13059 -1;13369 -1;14030 -1;14306 -1;14044 -1;14320 -1;14393 -1;14485 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-322555) 67108864, degreeTerms% "02399 1;02401 -1;05967 -1;07010 -1;09054 -2;09474 -2;12203 -1;12275 -1;13138 -1;13388 -1;14044 -2;14320 -2;14393 -1;14485 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02401 P003.1018;05967 R001.0379;07010 P003.1028;09054 P003.1042;09474 P003.1029;09054 P003.1050;09474 P003.1030;12203 P003.1043;12275 P003.1031;13138 P003.1071;13388 P003.1036;14044 P003.1046;14320 P003.1037;14044 P003.1052;14320 P003.1038;14393 R001.0378;14485 R001.0377"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03760
end
