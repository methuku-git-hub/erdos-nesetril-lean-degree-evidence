module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12864
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013
public import ENReplay.Keys.P020
public import ENReplay.Keys.P033
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1199823) 16777216, degreeTerms% "10967 1;10970 -1;19211 -1;27799 -1;27803 -1;29933 -2;33105 -1;33552 -2;33570 -1;34412 -2;20668 -1;29935 -1;37510 -1;35461 -1;40389 -2;40401 -1;40574 -2;21175 -1;33554 -1;36144 -1;42121 -1;42122 -1;42372 -2;21396 -1;34413 -1;36399 -1;42373 -1;42894 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10970 B12864.87;19211 B12864.88;20668 B12864.89;21175 B12864.154;21396 B12864.91;27799 B12864.92;29933 B12864.93;33552 B12864.94;34412 B12864.95;27803 B12864.96;29935 B12864.97;33554 B12864.98;34413 B12864.99;29933 B12864.100;37510 B12864.101;40389 B12864.102;40574 B12864.103;33105 B12864.104;35461 B12864.105;36144 B12864.155;36399 B12864.107;33552 B12864.108;40389 B12864.109;42121 B12864.110;42372 B12864.111;33570 B12864.112;40401 B12864.113;42122 B12864.114;42373 B12864.115;34412 B12864.116;40574 B12864.117;42372 B12864.118;42894 B12864.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2881525) 16777216, degreeTerms% "10967 1;10969 -1;19222 -1;27803 -1;27812 -1;29935 -2;33107 -1;33554 -1;33572 -2;34413 -2;20668 -1;29933 -1;37510 -1;35461 -1;40389 -1;40401 -2;40574 -2;21184 -1;33570 -1;36157 -1;42122 -1;42129 -1;42373 -2;21396 -1;34412 -1;36399 -1;42372 -1;42894 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10969 B12864.87;19222 B12864.120;20668 B12864.89;21184 B12864.174;21396 B12864.91;27803 B12864.122;29933 B12864.93;33570 B12864.123;34412 B12864.95;27812 B12864.124;29935 B12864.97;33572 B12864.125;34413 B12864.99;29935 B12864.126;37510 B12864.101;40401 B12864.127;40574 B12864.103;33107 B12864.128;35461 B12864.105;36157 B12864.129;36399 B12864.107;33554 B12864.130;40389 B12864.109;42122 B12864.131;42372 B12864.111;33572 B12864.132;40401 B12864.113;42129 B12864.133;42373 B12864.115;34413 B12864.134;40574 B12864.117;42373 B12864.135;42894 B12864.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2012, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10967 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (13056123) 67108864, degreeTerms% "10967 1;10968 -1;20811 -1;33105 -1;33107 -1;35461 -1;35678 -1;36144 -2;36157 -2;36399 -2;21175 -1;33552 -1;33554 -1;40389 -1;42121 -1;42122 -2;42372 -2;21184 -1;33570 -1;33572 -1;40401 -1;42129 -1;42373 -2;21396 -1;34412 -1;34413 -1;40574 -1;42894 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10968 B12864.87;20811 B12864.136;21175 B12864.154;21184 B12864.174;21396 B12864.91;33105 B12864.137;33552 B12864.94;33570 B12864.123;34412 B12864.95;33107 B12864.138;33554 B12864.98;33572 B12864.125;34413 B12864.99;35461 B12864.139;40389 B12864.102;40401 B12864.127;40574 B12864.103;35678 B12864.140;36144 B12864.155;36157 B12864.129;36399 B12864.107;36144 B12864.157;42121 B12864.110;42122 B12864.131;42372 B12864.111;36157 B12864.142;42122 B12864.114;42129 B12864.133;42373 B12864.115;36399 B12864.143;42372 B12864.118;42373 B12864.135;42894 B12864.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-13065) 4194304, degreeTerms% "10971 1;10975 -1;19225 -1;20671 -1;21187 -1;21399 -1;27879 -2;29942 -2;33584 -2;34422 -2;33867 -1;37511 -1;40411 -1;40584 -1;35003 -1;35474 -1;36165 -1;36416 -1;39335 -2;41491 -2;42132 -2;42389 -2;40578 -1;42895 -1;42991 -1;43050 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10975 B12864.183;19225 B12864.184;20671 B12864.185;21187 B12864.186;21399 B12864.187;27879 B12864.188;29942 B12864.189;33584 B12864.190;34422 B12864.191;27879 B12864.192;29942 B12864.193;33584 B12864.194;34422 B12864.195;33867 B12864.196;37511 B12864.197;40411 B12864.198;40584 B12864.199;35003 B12864.200;35474 B12864.201;36165 B12864.202;36416 B12864.203;39335 B12864.204;41491 B12864.205;42132 B12864.206;42389 B12864.207;39335 B12864.208;41491 B12864.209;42132 B12864.210;42389 B12864.211;40578 B12864.212;42895 B12864.213;42991 B12864.214;43050 B12864.215"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-13065) 4194304, degreeTerms% "10971 1;10975 -1;19225 -1;20671 -1;21187 -1;21399 -1;27879 -2;29942 -2;33584 -2;34422 -2;33867 -1;37511 -1;40411 -1;40584 -1;35003 -1;35474 -1;36165 -1;36416 -1;39335 -2;41491 -2;42132 -2;42389 -2;40578 -1;42895 -1;42991 -1;43050 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-96749) 67108864, degreeTerms% "10971 1;10974 -1;20942 -1;21187 -2;21399 -1;33119 -2;33584 -4;34422 -2;40341 -1;40411 -2;40584 -1;35894 -1;36165 -2;36416 -1;42058 -2;42132 -4;42389 -2;42936 -1;42991 -2;43050 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10974 B12864.216;20942 B12864.217;21187 B12864.186;21187 B12864.218;21399 B12864.187;33119 B12864.219;33584 B12864.190;33584 B12864.220;34422 B12864.191;33119 B12864.221;33584 B12864.194;33584 B12864.222;34422 B12864.195;40341 B12864.223;40411 B12864.198;40411 B12864.224;40584 B12864.199;35894 B12864.225;36165 B12864.202;36165 B12864.226;36416 B12864.203;42058 B12864.227;42132 B12864.206;42132 B12864.228;42389 B12864.207;42058 B12864.229;42132 B12864.210;42132 B12864.230;42389 B12864.211;42936 B12864.231;42991 B12864.214;42991 B12864.232;43050 B12864.215"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-539677) 67108864, degreeTerms% "10971 1;10973 -1;22839 -1;27879 -2;29942 -1;33119 -1;33584 -2;34422 -1;23928 -1;33867 -2;37511 -1;40341 -1;40411 -2;40584 -1;31540 -1;39335 -2;41491 -1;42058 -1;42132 -2;42389 -1;34421 -1;40578 -2;42895 -1;42936 -1;42991 -2;43050 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10973 B12864.233;22839 B12864.234;27879 B12864.188;27879 B12864.235;29942 B12864.189;33119 B12864.219;33584 B12864.190;33584 B12864.220;34422 B12864.191;23928 B12864.236;33867 B12864.196;33867 B12864.237;37511 B12864.197;40341 B12864.223;40411 B12864.198;40411 B12864.224;40584 B12864.199;31540 B12864.238;39335 B12864.204;39335 B12864.239;41491 B12864.205;42058 B12864.227;42132 B12864.206;42132 B12864.228;42389 B12864.207;34421 B12864.240;40578 B12864.212;40578 B12864.241;42895 B12864.213;42936 B12864.231;42991 B12864.214;42991 B12864.232;43050 B12864.215"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-539677) 67108864, degreeTerms% "10971 1;10973 -1;22839 -1;27879 -2;29942 -1;33119 -1;33584 -2;34422 -1;23928 -1;33867 -2;37511 -1;40341 -1;40411 -2;40584 -1;31540 -1;39335 -2;41491 -1;42058 -1;42132 -2;42389 -1;34421 -1;40578 -2;42895 -1;42936 -1;42991 -2;43050 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10971 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-24949) 16777216, degreeTerms% "10971 1;10972 -1;30323 -1;35003 -2;35474 -1;35894 -1;36165 -2;36416 -1;31540 -2;39335 -4;41491 -2;42058 -2;42132 -4;42389 -2;34421 -1;40578 -2;42895 -1;42936 -1;42991 -2;43050 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10972 B12864.216;30323 B12864.242;35003 B12864.200;35003 B12864.243;35474 B12864.201;35894 B12864.225;36165 B12864.202;36165 B12864.226;36416 B12864.203;31540 B12864.238;39335 B12864.204;39335 B12864.239;41491 B12864.205;42058 B12864.227;42132 B12864.206;42132 B12864.228;42389 B12864.207;31540 B12864.244;39335 B12864.208;39335 B12864.245;41491 B12864.209;42058 B12864.229;42132 B12864.210;42132 B12864.230;42389 B12864.211;34421 B12864.240;40578 B12864.212;40578 B12864.241;42895 B12864.213;42936 B12864.231;42991 B12864.214;42991 B12864.232;43050 B12864.215"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-411895) 33554432, degreeTerms% "10976 1;10982 -1;19226 -1;20672 -1;21188 -1;21400 -1;27869 -1;29943 -1;33585 -1;34423 -1;27880 -1;29944 -1;33587 -1;34424 -1;33839 -1;37512 -1;40413 -1;40586 -1;35006 -1;35476 -1;36168 -1;36419 -1;39275 -1;41493 -1;42134 -1;42391 -1;39313 -1;41494 -1;42135 -1;42392 -1;40557 -1;42897 -1;42992 -1;43051 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10982 B12864.216;19226 B12864.184;20672 B12864.185;21188 B12864.186;21400 B12864.187;27869 B12864.188;29943 B12864.189;33585 B12864.190;34423 B12864.191;27880 B12864.192;29944 B12864.193;33587 B12864.194;34424 B12864.195;33839 B12864.196;37512 B12864.197;40413 B12864.198;40586 B12864.199;35006 B12864.200;35476 B12864.201;36168 B12864.202;36419 B12864.203;39275 B12864.204;41493 B12864.205;42134 B12864.206;42391 B12864.207;39313 B12864.208;41494 B12864.209;42135 B12864.210;42392 B12864.211;40557 B12864.212;42897 B12864.213;42992 B12864.214;43051 B12864.215"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-162465) 67108864, degreeTerms% "10976 1;10981 -1;19229 -1;20672 -1;21191 -1;21400 -1;27883 -1;29943 -1;33589 -1;34423 -1;27886 -1;29944 -1;33590 -1;34424 -1;33849 -1;37512 -1;40415 -1;40586 -1;35008 -1;35476 -1;36170 -1;36419 -1;39286 -1;41493 -1;42137 -1;42391 -1;39320 -1;41494 -1;42138 -1;42392 -1;40566 -1;42897 -1;42994 -1;43051 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10981 B12864.216;19229 B12864.246;20672 B12864.185;21191 B12864.218;21400 B12864.187;27883 B12864.235;29943 B12864.189;33589 B12864.220;34423 B12864.191;27886 B12864.247;29944 B12864.193;33590 B12864.222;34424 B12864.195;33849 B12864.237;37512 B12864.197;40415 B12864.224;40586 B12864.199;35008 B12864.243;35476 B12864.201;36170 B12864.226;36419 B12864.203;39286 B12864.239;41493 B12864.205;42137 B12864.228;42391 B12864.207;39320 B12864.245;41494 B12864.209;42138 B12864.230;42392 B12864.211;40566 B12864.241;42897 B12864.213;42994 B12864.232;43051 B12864.215"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-471703) 67108864, degreeTerms% "10976 1;10980 -1;20943 -1;21188 -1;21191 -1;21400 -1;33120 -1;33585 -1;33589 -1;34423 -1;33121 -1;33587 -1;33590 -1;34424 -1;40342 -1;40413 -1;40415 -1;40586 -1;35896 -1;36168 -1;36170 -1;36419 -1;42059 -1;42134 -1;42137 -1;42391 -1;42060 -1;42135 -1;42138 -1;42392 -1;42937 -1;42992 -1;42994 -1;43051 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10980 B12864.216;20943 B12864.217;21188 B12864.186;21191 B12864.218;21400 B12864.187;33120 B12864.219;33585 B12864.190;33589 B12864.220;34423 B12864.191;33121 B12864.221;33587 B12864.194;33590 B12864.222;34424 B12864.195;40342 B12864.223;40413 B12864.198;40415 B12864.224;40586 B12864.199;35896 B12864.225;36168 B12864.202;36170 B12864.226;36419 B12864.203;42059 B12864.227;42134 B12864.206;42137 B12864.228;42391 B12864.207;42060 B12864.248;42135 B12864.210;42138 B12864.230;42392 B12864.211;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-411507) 33554432, degreeTerms% "10976 1;10979 -1;22816 -1;27869 -1;27883 -1;29943 -1;33120 -1;33585 -1;33589 -1;34423 -1;23919 -1;33839 -1;33849 -1;37512 -1;40342 -1;40413 -1;40415 -1;40586 -1;31522 -1;39275 -1;39286 -1;41493 -1;42059 -1;42134 -1;42137 -1;42391 -1;34402 -1;40557 -1;40566 -1;42897 -1;42937 -1;42992 -1;42994 -1;43051 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10979 B12864.216;22816 B12864.234;27869 B12864.188;27883 B12864.235;29943 B12864.189;33120 B12864.219;33585 B12864.190;33589 B12864.220;34423 B12864.191;23919 B12864.236;33839 B12864.196;33849 B12864.237;37512 B12864.197;40342 B12864.223;40413 B12864.198;40415 B12864.224;40586 B12864.199;31522 B12864.238;39275 B12864.204;39286 B12864.239;41493 B12864.205;42059 B12864.227;42134 B12864.206;42137 B12864.228;42391 B12864.207;34402 B12864.240;40557 B12864.212;40566 B12864.241;42897 B12864.213;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1110831) 67108864, degreeTerms% "10976 1;10978 -1;22833 -1;27880 -1;27886 -1;29944 -1;33121 -1;33587 -1;33590 -1;34424 -1;23919 -1;33839 -1;33849 -1;37512 -1;40342 -1;40413 -1;40415 -1;40586 -1;31536 -1;39313 -1;39320 -1;41494 -1;42060 -1;42135 -1;42138 -1;42392 -1;34402 -1;40557 -1;40566 -1;42897 -1;42937 -1;42992 -1;42994 -1;43051 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10978 B12864.216;22833 B12864.249;27880 B12864.192;27886 B12864.247;29944 B12864.193;33121 B12864.221;33587 B12864.194;33590 B12864.222;34424 B12864.195;23919 B12864.236;33839 B12864.196;33849 B12864.237;37512 B12864.197;40342 B12864.223;40413 B12864.198;40415 B12864.224;40586 B12864.199;31536 B12864.244;39313 B12864.208;39320 B12864.245;41494 B12864.209;42060 B12864.248;42135 B12864.210;42138 B12864.230;42392 B12864.211;34402 B12864.240;40557 B12864.212;40566 B12864.241;42897 B12864.213;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10976 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1488045) 67108864, degreeTerms% "10976 1;10977 -1;30319 -1;35006 -1;35008 -1;35476 -1;35896 -1;36168 -1;36170 -1;36419 -1;31522 -1;39275 -1;39286 -1;41493 -1;42059 -1;42134 -1;42137 -1;42391 -1;31536 -1;39313 -1;39320 -1;41494 -1;42060 -1;42135 -1;42138 -1;42392 -1;34402 -1;40557 -1;40566 -1;42897 -1;42937 -1;42992 -1;42994 -1;43051 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10977 B12864.216;30319 B12864.242;35006 B12864.200;35008 B12864.243;35476 B12864.201;35896 B12864.225;36168 B12864.202;36170 B12864.226;36419 B12864.203;31522 B12864.238;39275 B12864.204;39286 B12864.239;41493 B12864.205;42059 B12864.227;42134 B12864.206;42137 B12864.228;42391 B12864.207;31536 B12864.244;39313 B12864.208;39320 B12864.245;41494 B12864.209;42060 B12864.248;42135 B12864.210;42138 B12864.230;42392 B12864.211;34402 B12864.240;40557 B12864.212;40566 B12864.241;42897 B12864.213;42937 B12864.231;42992 B12864.214;42994 B12864.232;43051 B12864.215"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (64869) 67108864, degreeTerms% "10983 1;10988 -1;19227 -1;20673 -1;21190 -1;21401 -1;27881 -2;29946 -2;33588 -2;34425 -2;33868 -1;37514 -1;40414 -1;40587 -1;35004 -1;35475 -1;36167 -1;36418 -1;39331 -2;41495 -2;42136 -2;42393 -2;40576 -1;42898 -1;42993 -1;43052 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10988 B12864.216;19227 B12864.184;20673 B12864.185;21190 B12864.186;21401 B12864.187;27881 B12864.188;29946 B12864.189;33588 B12864.190;34425 B12864.191;27881 B12864.192;29946 B12864.193;33588 B12864.194;34425 B12864.195;33868 B12864.196;37514 B12864.197;40414 B12864.198;40587 B12864.199;35004 B12864.200;35475 B12864.201;36167 B12864.202;36418 B12864.203;39331 B12864.204;41495 B12864.205;42136 B12864.206;42393 B12864.207;39331 B12864.208;41495 B12864.209;42136 B12864.210;42393 B12864.211;40576 B12864.212;42898 B12864.213;42993 B12864.214;43052 B12864.215"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (14583) 16777216, degreeTerms% "10983 1;10987 -1;19230 -1;20673 -1;21192 -1;21401 -1;27887 -2;29946 -2;33591 -2;34425 -2;33870 -1;37514 -1;40416 -1;40587 -1;35007 -1;35475 -1;36169 -1;36418 -1;39337 -2;41495 -2;42139 -2;42393 -2;40580 -1;42898 -1;42995 -1;43052 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10987 B12864.216;19230 B12864.246;20673 B12864.185;21192 B12864.218;21401 B12864.187;27887 B12864.235;29946 B12864.189;33591 B12864.220;34425 B12864.191;27887 B12864.247;29946 B12864.193;33591 B12864.222;34425 B12864.195;33870 B12864.237;37514 B12864.197;40416 B12864.224;40587 B12864.199;35007 B12864.243;35475 B12864.201;36169 B12864.226;36418 B12864.203;39337 B12864.239;41495 B12864.205;42139 B12864.228;42393 B12864.207;39337 B12864.245;41495 B12864.209;42139 B12864.230;42393 B12864.211;40580 B12864.241;42898 B12864.213;42995 B12864.232;43052 B12864.215"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-280239) 67108864, degreeTerms% "10983 1;10986 -1;20944 -1;21190 -1;21192 -1;21401 -1;33122 -2;33588 -2;33591 -2;34425 -2;40343 -1;40414 -1;40416 -1;40587 -1;35895 -1;36167 -1;36169 -1;36418 -1;42060 -2;42136 -2;42139 -2;42393 -2;42938 -1;42993 -1;42995 -1;43052 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10986 B12864.216;20944 B12864.217;21190 B12864.186;21192 B12864.218;21401 B12864.187;33122 B12864.219;33588 B12864.190;33591 B12864.220;34425 B12864.191;33122 B12864.221;33588 B12864.194;33591 B12864.222;34425 B12864.195;40343 B12864.223;40414 B12864.198;40416 B12864.224;40587 B12864.199;35895 B12864.225;36167 B12864.202;36169 B12864.226;36418 B12864.203;42060 B12864.227;42136 B12864.206;42139 B12864.228;42393 B12864.207;42060 B12864.229;42136 B12864.210;42139 B12864.230;42393 B12864.211;42938 B12864.231;42993 B12864.214;42995 B12864.232;43052 B12864.215"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (10739) 2097152, degreeTerms% "10983 1;10985 -1;22840 -1;27881 -1;27887 -1;29946 -1;33122 -1;33588 -1;33591 -1;34425 -1;23929 -1;33868 -1;33870 -1;37514 -1;40343 -1;40414 -1;40416 -1;40587 -1;31536 -1;39331 -1;39337 -1;41495 -1;42060 -1;42136 -1;42139 -1;42393 -1;34418 -1;40576 -1;40580 -1;42898 -1;42938 -1;42993 -1;42995 -1;43052 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10985 B12864.233;22840 B12864.234;27881 B12864.188;27887 B12864.235;29946 B12864.189;33122 B12864.219;33588 B12864.190;33591 B12864.220;34425 B12864.191;23929 B12864.236;33868 B12864.196;33870 B12864.237;37514 B12864.197;40343 B12864.223;40414 B12864.198;40416 B12864.224;40587 B12864.199;31536 B12864.250;39331 B12864.204;39337 B12864.239;41495 B12864.205;42060 B12864.227;42136 B12864.206;42139 B12864.228;42393 B12864.207;34418 B12864.240;40576 B12864.212;40580 B12864.241;42898 B12864.213;42938 B12864.231;42993 B12864.214;42995 B12864.232;43052 B12864.215"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (10739) 2097152, degreeTerms% "10983 1;10985 -1;22840 -1;27881 -1;27887 -1;29946 -1;33122 -1;33588 -1;33591 -1;34425 -1;23929 -1;33868 -1;33870 -1;37514 -1;40343 -1;40414 -1;40416 -1;40587 -1;31536 -1;39331 -1;39337 -1;41495 -1;42060 -1;42136 -1;42139 -1;42393 -1;34418 -1;40576 -1;40580 -1;42898 -1;42938 -1;42993 -1;42995 -1;43052 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10983 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (49897) 67108864, degreeTerms% "10983 1;10984 -1;30308 -1;35004 -1;35007 -1;35475 -1;35895 -1;36167 -1;36169 -1;36418 -1;31536 -2;39331 -2;39337 -2;41495 -2;42060 -2;42136 -2;42139 -2;42393 -2;34418 -1;40576 -1;40580 -1;42898 -1;42938 -1;42993 -1;42995 -1;43052 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10984 B12864.216;30308 B12864.242;35004 B12864.200;35007 B12864.243;35475 B12864.201;35895 B12864.225;36167 B12864.202;36169 B12864.226;36418 B12864.203;31536 B12864.250;39331 B12864.204;39337 B12864.239;41495 B12864.205;42060 B12864.227;42136 B12864.206;42139 B12864.228;42393 B12864.207;31536 B12864.251;39331 B12864.208;39337 B12864.245;41495 B12864.209;42060 B12864.229;42136 B12864.210;42139 B12864.230;42393 B12864.211;34418 B12864.240;40576 B12864.212;40580 B12864.241;42898 B12864.213;42938 B12864.231;42993 B12864.214;42995 B12864.232;43052 B12864.215"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-64735) 8388608, degreeTerms% "10989 1;10994 -1;19231 -1;20674 -1;21193 -1;21402 -1;27884 -1;29947 -1;33592 -1;34426 -1;27888 -1;29949 -1;33594 -1;34427 -1;33863 -1;37516 -1;40419 -1;40590 -1;35009 -1;35477 -1;36172 -1;36421 -1;39305 -1;41498 -1;42143 -1;42397 -1;39326 -1;41499 -1;42144 -1;42398 -1;40573 -1;42901 -1;42996 -1;43053 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10994 B12864.183;19231 B12864.184;20674 B12864.185;21193 B12864.186;21402 B12864.187;27884 B12864.188;29947 B12864.189;33592 B12864.190;34426 B12864.191;27888 B12864.192;29949 B12864.193;33594 B12864.194;34427 B12864.195;33863 B12864.196;37516 B12864.197;40419 B12864.198;40590 B12864.199;35009 B12864.200;35477 B12864.201;36172 B12864.202;36421 B12864.203;39305 B12864.204;41498 B12864.205;42143 B12864.206;42397 B12864.207;39326 B12864.208;41499 B12864.209;42144 B12864.210;42398 B12864.211;40573 B12864.212;42901 B12864.213;42996 B12864.214;43053 B12864.215"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-64735) 8388608, degreeTerms% "10989 1;10994 -1;19231 -1;20674 -1;21193 -1;21402 -1;27884 -1;29947 -1;33592 -1;34426 -1;27888 -1;29949 -1;33594 -1;34427 -1;33863 -1;37516 -1;40419 -1;40590 -1;35009 -1;35477 -1;36172 -1;36421 -1;39305 -1;41498 -1;42143 -1;42397 -1;39326 -1;41499 -1;42144 -1;42398 -1;40573 -1;42901 -1;42996 -1;43053 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-184651) 33554432, degreeTerms% "10989 1;10993 -1;20934 -1;21193 -2;21402 -1;33123 -1;33592 -2;34426 -1;33125 -1;33594 -2;34427 -1;40345 -1;40419 -2;40590 -1;35889 -1;36172 -2;36421 -1;42062 -1;42143 -2;42397 -1;42063 -1;42144 -2;42398 -1;42939 -1;42996 -2;43053 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10993 B12864.216;20934 B12864.217;21193 B12864.186;21193 B12864.218;21402 B12864.187;33123 B12864.219;33592 B12864.190;33592 B12864.220;34426 B12864.191;33125 B12864.221;33594 B12864.194;33594 B12864.222;34427 B12864.195;40345 B12864.223;40419 B12864.198;40419 B12864.224;40590 B12864.199;35889 B12864.225;36172 B12864.202;36172 B12864.226;36421 B12864.203;42062 B12864.227;42143 B12864.206;42143 B12864.228;42397 B12864.207;42063 B12864.229;42144 B12864.210;42144 B12864.230;42398 B12864.211;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-658791) 33554432, degreeTerms% "10989 1;10992 -1;22823 -1;27884 -2;29947 -1;33123 -1;33592 -2;34426 -1;23926 -1;33863 -2;37516 -1;40345 -1;40419 -2;40590 -1;31529 -1;39305 -2;41498 -1;42062 -1;42143 -2;42397 -1;34414 -1;40573 -2;42901 -1;42939 -1;42996 -2;43053 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10992 B12864.216;22823 B12864.234;27884 B12864.188;27884 B12864.235;29947 B12864.189;33123 B12864.219;33592 B12864.190;33592 B12864.220;34426 B12864.191;23926 B12864.236;33863 B12864.196;33863 B12864.237;37516 B12864.197;40345 B12864.223;40419 B12864.198;40419 B12864.224;40590 B12864.199;31529 B12864.250;39305 B12864.204;39305 B12864.239;41498 B12864.205;42062 B12864.227;42143 B12864.206;42143 B12864.228;42397 B12864.207;34414 B12864.240;40573 B12864.212;40573 B12864.241;42901 B12864.213;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (184381) 67108864, degreeTerms% "10989 1;10991 -1;22837 -1;27888 -2;29949 -1;33125 -1;33594 -2;34427 -1;23926 -1;33863 -2;37516 -1;40345 -1;40419 -2;40590 -1;31539 -1;39326 -2;41499 -1;42063 -1;42144 -2;42398 -1;34414 -1;40573 -2;42901 -1;42939 -1;42996 -2;43053 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10991 B12864.216;22837 B12864.249;27888 B12864.192;27888 B12864.247;29949 B12864.193;33125 B12864.221;33594 B12864.194;33594 B12864.222;34427 B12864.195;23926 B12864.236;33863 B12864.196;33863 B12864.237;37516 B12864.197;40345 B12864.223;40419 B12864.198;40419 B12864.224;40590 B12864.199;31539 B12864.244;39326 B12864.208;39326 B12864.245;41499 B12864.209;42063 B12864.229;42144 B12864.210;42144 B12864.230;42398 B12864.211;34414 B12864.240;40573 B12864.212;40573 B12864.241;42901 B12864.213;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10989 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-222517) 33554432, degreeTerms% "10989 1;10990 -1;30322 -1;35009 -2;35477 -1;35889 -1;36172 -2;36421 -1;31529 -1;39305 -2;41498 -1;42062 -1;42143 -2;42397 -1;31539 -1;39326 -2;41499 -1;42063 -1;42144 -2;42398 -1;34414 -1;40573 -2;42901 -1;42939 -1;42996 -2;43053 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10990 B12864.216;30322 B12864.242;35009 B12864.200;35009 B12864.243;35477 B12864.201;35889 B12864.225;36172 B12864.202;36172 B12864.226;36421 B12864.203;31529 B12864.250;39305 B12864.204;39305 B12864.239;41498 B12864.205;42062 B12864.227;42143 B12864.206;42143 B12864.228;42397 B12864.207;31539 B12864.244;39326 B12864.208;39326 B12864.245;41499 B12864.209;42063 B12864.229;42144 B12864.210;42144 B12864.230;42398 B12864.211;34414 B12864.240;40573 B12864.212;40573 B12864.241;42901 B12864.213;42939 B12864.231;42996 B12864.214;42996 B12864.232;43053 B12864.215"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (569917) 67108864, degreeTerms% "10995 1;11001 -1;19232 -1;20675 -1;21195 -1;21403 -1;27868 -1;29950 -1;33596 -1;34429 -1;27889 -1;29961 -1;33617 -1;34441 -1;33831 -1;37517 -1;40428 -1;40600 -1;35024 -1;35487 -1;36189 -1;36439 -1;39267 -1;41512 -1;42157 -1;42412 -1;39309 -1;41522 -1;42168 -1;42423 -1;40550 -1;42902 -1;42997 -1;43054 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11001 B12864.216;19232 B12864.184;20675 B12864.185;21195 B12864.186;21403 B12864.187;27868 B12864.188;29950 B12864.189;33596 B12864.190;34429 B12864.191;27889 B12864.192;29961 B12864.193;33617 B12864.194;34441 B12864.195;33831 B12864.196;37517 B12864.197;40428 B12864.198;40600 B12864.199;35024 B12864.200;35487 B12864.201;36189 B12864.202;36439 B12864.203;39267 B12864.204;41512 B12864.205;42157 B12864.206;42412 B12864.207;39309 B12864.208;41522 B12864.209;42168 B12864.210;42423 B12864.211;40550 B12864.212;42902 B12864.213;42997 B12864.214;43054 B12864.215"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-236335) 67108864, degreeTerms% "10995 1;11000 -1;19250 -1;20675 -1;21216 -1;21403 -1;27913 -1;29950 -1;33634 -1;34429 -1;27928 -1;29961 -1;33641 -1;34441 -1;33843 -1;37517 -1;40445 -1;40600 -1;35036 -1;35487 -1;36203 -1;36439 -1;39279 -1;41512 -1;42187 -1;42412 -1;39317 -1;41522 -1;42195 -1;42423 -1;40559 -1;42902 -1;43009 -1;43054 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11000 B12864.216;19250 B12864.246;20675 B12864.185;21216 B12864.218;21403 B12864.187;27913 B12864.235;29950 B12864.189;33634 B12864.220;34429 B12864.191;27928 B12864.247;29961 B12864.193;33641 B12864.222;34441 B12864.195;33843 B12864.237;37517 B12864.197;40445 B12864.224;40600 B12864.199;35036 B12864.243;35487 B12864.201;36203 B12864.226;36439 B12864.203;39279 B12864.239;41512 B12864.205;42187 B12864.228;42412 B12864.207;39317 B12864.245;41522 B12864.209;42195 B12864.230;42423 B12864.211;40559 B12864.241;42902 B12864.213;43009 B12864.232;43054 B12864.215"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1502147) 67108864, degreeTerms% "10995 1;10999 -1;20945 -1;21195 -1;21216 -1;21403 -1;33127 -1;33596 -1;33634 -1;34429 -1;33137 -1;33617 -1;33641 -1;34441 -1;40346 -1;40428 -1;40445 -1;40600 -1;35903 -1;36189 -1;36203 -1;36439 -1;42064 -1;42157 -1;42187 -1;42412 -1;42071 -1;42168 -1;42195 -1;42423 -1;42940 -1;42997 -1;43009 -1;43054 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10999 B12864.216;20945 B12864.217;21195 B12864.186;21216 B12864.218;21403 B12864.187;33127 B12864.219;33596 B12864.190;33634 B12864.220;34429 B12864.191;33137 B12864.221;33617 B12864.194;33641 B12864.222;34441 B12864.195;40346 B12864.223;40428 B12864.198;40445 B12864.224;40600 B12864.199;35903 B12864.225;36189 B12864.202;36203 B12864.226;36439 B12864.203;42064 B12864.227;42157 B12864.206;42187 B12864.228;42412 B12864.207;42071 B12864.248;42168 B12864.210;42195 B12864.230;42423 B12864.211;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (383677) 67108864, degreeTerms% "10995 1;10998 -1;22809 -1;27868 -1;27913 -1;29950 -1;33127 -1;33596 -1;33634 -1;34429 -1;23913 -1;33831 -1;33843 -1;37517 -1;40346 -1;40428 -1;40445 -1;40600 -1;31516 -1;39267 -1;39279 -1;41512 -1;42064 -1;42157 -1;42187 -1;42412 -1;34391 -1;40550 -1;40559 -1;42902 -1;42940 -1;42997 -1;43009 -1;43054 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10998 B12864.216;22809 B12864.234;27868 B12864.188;27913 B12864.235;29950 B12864.189;33127 B12864.219;33596 B12864.190;33634 B12864.220;34429 B12864.191;23913 B12864.236;33831 B12864.196;33843 B12864.237;37517 B12864.197;40346 B12864.223;40428 B12864.198;40445 B12864.224;40600 B12864.199;31516 B12864.238;39267 B12864.204;39279 B12864.239;41512 B12864.205;42064 B12864.227;42157 B12864.206;42187 B12864.228;42412 B12864.207;34391 B12864.240;40550 B12864.212;40559 B12864.241;42902 B12864.213;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (8497) 67108864, degreeTerms% "10995 1;10997 -1;22830 -1;27889 -1;27928 -1;29961 -1;33137 -1;33617 -1;33641 -1;34441 -1;23913 -1;33831 -1;33843 -1;37517 -1;40346 -1;40428 -1;40445 -1;40600 -1;31530 -1;39309 -1;39317 -1;41522 -1;42071 -1;42168 -1;42195 -1;42423 -1;34391 -1;40550 -1;40559 -1;42902 -1;42940 -1;42997 -1;43009 -1;43054 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10997 B12864.216;22830 B12864.249;27889 B12864.192;27928 B12864.247;29961 B12864.193;33137 B12864.221;33617 B12864.194;33641 B12864.222;34441 B12864.195;23913 B12864.236;33831 B12864.196;33843 B12864.237;37517 B12864.197;40346 B12864.223;40428 B12864.198;40445 B12864.224;40600 B12864.199;31530 B12864.244;39309 B12864.208;39317 B12864.245;41522 B12864.209;42071 B12864.248;42168 B12864.210;42195 B12864.230;42423 B12864.211;34391 B12864.240;40550 B12864.212;40559 B12864.241;42902 B12864.213;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows13008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10995 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-308549) 16777216, degreeTerms% "10995 1;10996 -1;30313 -1;35024 -1;35036 -1;35487 -1;35903 -1;36189 -1;36203 -1;36439 -1;31516 -1;39267 -1;39279 -1;41512 -1;42064 -1;42157 -1;42187 -1;42412 -1;31530 -1;39309 -1;39317 -1;41522 -1;42071 -1;42168 -1;42195 -1;42423 -1;34391 -1;40550 -1;40559 -1;42902 -1;42940 -1;42997 -1;43009 -1;43054 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10996 B12864.216;30313 B12864.242;35024 B12864.200;35036 B12864.243;35487 B12864.201;35903 B12864.225;36189 B12864.202;36203 B12864.226;36439 B12864.203;31516 B12864.238;39267 B12864.204;39279 B12864.239;41512 B12864.205;42064 B12864.227;42157 B12864.206;42187 B12864.228;42412 B12864.207;31530 B12864.244;39309 B12864.208;39317 B12864.245;41522 B12864.209;42071 B12864.248;42168 B12864.210;42195 B12864.230;42423 B12864.211;34391 B12864.240;40550 B12864.212;40559 B12864.241;42902 B12864.213;42940 B12864.231;42997 B12864.214;43009 B12864.232;43054 B12864.215"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (43075) 67108864, degreeTerms% "11002 1;11007 -1;19233 -1;20676 -1;21196 -1;21404 -1;27870 -2;29951 -2;33598 -2;34431 -2;33835 -1;37518 -1;40429 -1;40601 -1;35025 -1;35488 -1;36190 -1;36440 -1;39271 -2;41513 -2;42158 -2;42413 -2;40553 -1;42903 -1;42998 -1;43055 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11007 B12864.216;19233 B12864.184;20676 B12864.185;21196 B12864.186;21404 B12864.187;27870 B12864.188;29951 B12864.189;33598 B12864.190;34431 B12864.191;27870 B12864.192;29951 B12864.193;33598 B12864.194;34431 B12864.195;33835 B12864.196;37518 B12864.197;40429 B12864.198;40601 B12864.199;35025 B12864.200;35488 B12864.201;36190 B12864.202;36440 B12864.203;39271 B12864.204;41513 B12864.205;42158 B12864.206;42413 B12864.207;39271 B12864.208;41513 B12864.209;42158 B12864.210;42413 B12864.211;40553 B12864.212;42903 B12864.213;42998 B12864.214;43055 B12864.215"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-308905) 33554432, degreeTerms% "11002 1;11006 -1;19251 -1;20676 -1;21217 -1;21404 -1;27916 -2;29951 -2;33635 -2;34431 -2;33846 -1;37518 -1;40446 -1;40601 -1;35037 -1;35488 -1;36204 -1;36440 -1;39283 -2;41513 -2;42188 -2;42413 -2;40562 -1;42903 -1;43010 -1;43055 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11006 B12864.216;19251 B12864.246;20676 B12864.185;21217 B12864.218;21404 B12864.187;27916 B12864.235;29951 B12864.189;33635 B12864.220;34431 B12864.191;27916 B12864.247;29951 B12864.193;33635 B12864.222;34431 B12864.195;33846 B12864.237;37518 B12864.197;40446 B12864.224;40601 B12864.199;35037 B12864.243;35488 B12864.201;36204 B12864.226;36440 B12864.203;39283 B12864.239;41513 B12864.205;42188 B12864.228;42413 B12864.207;39283 B12864.245;41513 B12864.209;42188 B12864.230;42413 B12864.211;40562 B12864.241;42903 B12864.213;43010 B12864.232;43055 B12864.215"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1067997) 67108864, degreeTerms% "11002 1;11005 -1;20946 -1;21196 -1;21217 -1;21404 -1;33128 -2;33598 -2;33635 -2;34431 -2;40347 -1;40429 -1;40446 -1;40601 -1;35904 -1;36190 -1;36204 -1;36440 -1;42065 -2;42158 -2;42188 -2;42413 -2;42941 -1;42998 -1;43010 -1;43055 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11005 B12864.216;20946 B12864.217;21196 B12864.186;21217 B12864.218;21404 B12864.187;33128 B12864.219;33598 B12864.190;33635 B12864.220;34431 B12864.191;33128 B12864.221;33598 B12864.194;33635 B12864.222;34431 B12864.195;40347 B12864.223;40429 B12864.198;40446 B12864.224;40601 B12864.199;35904 B12864.225;36190 B12864.202;36204 B12864.226;36440 B12864.203;42065 B12864.252;42158 B12864.206;42188 B12864.228;42413 B12864.207;42065 B12864.248;42158 B12864.210;42188 B12864.230;42413 B12864.211;42941 B12864.231;42998 B12864.214;43010 B12864.232;43055 B12864.215"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-154005) 67108864, degreeTerms% "11002 1;11004 -1;22813 -1;27870 -1;27916 -1;29951 -1;33128 -1;33598 -1;33635 -1;34431 -1;23916 -1;33835 -1;33846 -1;37518 -1;40347 -1;40429 -1;40446 -1;40601 -1;31519 -1;39271 -1;39283 -1;41513 -1;42065 -1;42158 -1;42188 -1;42413 -1;34395 -1;40553 -1;40562 -1;42903 -1;42941 -1;42998 -1;43010 -1;43055 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11004 B12864.233;22813 B12864.234;27870 B12864.188;27916 B12864.235;29951 B12864.189;33128 B12864.219;33598 B12864.190;33635 B12864.220;34431 B12864.191;23916 B12864.236;33835 B12864.196;33846 B12864.237;37518 B12864.197;40347 B12864.223;40429 B12864.198;40446 B12864.224;40601 B12864.199;31519 B12864.238;39271 B12864.204;39283 B12864.239;41513 B12864.205;42065 B12864.252;42158 B12864.206;42188 B12864.228;42413 B12864.207;34395 B12864.240;40553 B12864.212;40562 B12864.241;42903 B12864.213;42941 B12864.231;42998 B12864.214;43010 B12864.232;43055 B12864.215"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-154005) 67108864, degreeTerms% "11002 1;11004 -1;22813 -1;27870 -1;27916 -1;29951 -1;33128 -1;33598 -1;33635 -1;34431 -1;23916 -1;33835 -1;33846 -1;37518 -1;40347 -1;40429 -1;40446 -1;40601 -1;31519 -1;39271 -1;39283 -1;41513 -1;42065 -1;42158 -1;42188 -1;42413 -1;34395 -1;40553 -1;40562 -1;42903 -1;42941 -1;42998 -1;43010 -1;43055 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11002 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-757601) 67108864, degreeTerms% "11002 1;11003 -1;30316 -1;35025 -1;35037 -1;35488 -1;35904 -1;36190 -1;36204 -1;36440 -1;31519 -2;39271 -2;39283 -2;41513 -2;42065 -2;42158 -2;42188 -2;42413 -2;34395 -1;40553 -1;40562 -1;42903 -1;42941 -1;42998 -1;43010 -1;43055 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11003 B12864.216;30316 B12864.242;35025 B12864.200;35037 B12864.243;35488 B12864.201;35904 B12864.225;36190 B12864.202;36204 B12864.226;36440 B12864.203;31519 B12864.238;39271 B12864.204;39283 B12864.239;41513 B12864.205;42065 B12864.252;42158 B12864.206;42188 B12864.228;42413 B12864.207;31519 B12864.244;39271 B12864.208;39283 B12864.245;41513 B12864.209;42065 B12864.248;42158 B12864.210;42188 B12864.230;42413 B12864.211;34395 B12864.240;40553 B12864.212;40562 B12864.241;42903 B12864.213;42941 B12864.231;42998 B12864.214;43010 B12864.232;43055 B12864.215"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-491087) 67108864, degreeTerms% "11008 1;11014 -1;19234 -1;20677 -1;21198 -1;21405 -1;27871 -1;29953 -1;33599 -1;34432 -1;27890 -1;29963 -1;33618 -1;34442 -1;33840 -1;37520 -1;40430 -1;40602 -1;35013 -1;35481 -1;36183 -1;36433 -1;39274 -1;41514 -1;42159 -1;42414 -1;39312 -1;41523 -1;42169 -1;42424 -1;40556 -1;42904 -1;42999 -1;43056 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11014 B12864.216;19234 B12864.184;20677 B12864.185;21198 B12864.186;21405 B12864.187;27871 B12864.188;29953 B12864.189;33599 B12864.190;34432 B12864.191;27890 B12864.192;29963 B12864.193;33618 B12864.194;34442 B12864.195;33840 B12864.196;37520 B12864.197;40430 B12864.198;40602 B12864.199;35013 B12864.200;35481 B12864.201;36183 B12864.202;36433 B12864.203;39274 B12864.204;41514 B12864.205;42159 B12864.206;42414 B12864.207;39312 B12864.208;41523 B12864.209;42169 B12864.210;42424 B12864.211;40556 B12864.212;42904 B12864.213;42999 B12864.214;43056 B12864.215"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-243545) 33554432, degreeTerms% "11008 1;11013 -1;19252 -1;20677 -1;21218 -1;21405 -1;27917 -1;29953 -1;33636 -1;34432 -1;27929 -1;29963 -1;33642 -1;34442 -1;33852 -1;37520 -1;40447 -1;40602 -1;35033 -1;35481 -1;36199 -1;36433 -1;39288 -1;41514 -1;42189 -1;42414 -1;39322 -1;41523 -1;42196 -1;42424 -1;40568 -1;42904 -1;43011 -1;43056 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11013 B12864.216;19252 B12864.246;20677 B12864.185;21218 B12864.218;21405 B12864.187;27917 B12864.235;29953 B12864.189;33636 B12864.220;34432 B12864.191;27929 B12864.247;29963 B12864.193;33642 B12864.222;34442 B12864.195;33852 B12864.237;37520 B12864.197;40447 B12864.224;40602 B12864.199;35033 B12864.243;35481 B12864.201;36199 B12864.226;36433 B12864.203;39288 B12864.239;41514 B12864.205;42189 B12864.228;42414 B12864.207;39322 B12864.245;41523 B12864.209;42196 B12864.230;42424 B12864.211;40568 B12864.241;42904 B12864.213;43011 B12864.232;43056 B12864.215"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1627973) 33554432, degreeTerms% "11008 1;11012 -1;20947 -1;21198 -1;21218 -1;21405 -1;33129 -1;33599 -1;33636 -1;34432 -1;33138 -1;33618 -1;33642 -1;34442 -1;40348 -1;40430 -1;40447 -1;40602 -1;35899 -1;36183 -1;36199 -1;36433 -1;42065 -1;42159 -1;42189 -1;42414 -1;42072 -1;42169 -1;42196 -1;42424 -1;42942 -1;42999 -1;43011 -1;43056 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11012 B12864.216;20947 B12864.217;21198 B12864.186;21218 B12864.218;21405 B12864.187;33129 B12864.219;33599 B12864.190;33636 B12864.220;34432 B12864.191;33138 B12864.221;33618 B12864.194;33642 B12864.222;34442 B12864.195;40348 B12864.223;40430 B12864.198;40447 B12864.224;40602 B12864.199;35899 B12864.225;36183 B12864.202;36199 B12864.226;36433 B12864.203;42065 B12864.227;42159 B12864.206;42189 B12864.228;42414 B12864.207;42072 B12864.229;42169 B12864.210;42196 B12864.230;42424 B12864.211;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-177999) 33554432, degreeTerms% "11008 1;11011 -1;22817 -1;27871 -1;27917 -1;29953 -1;33129 -1;33599 -1;33636 -1;34432 -1;23920 -1;33840 -1;33852 -1;37520 -1;40348 -1;40430 -1;40447 -1;40602 -1;31519 -1;39274 -1;39288 -1;41514 -1;42065 -1;42159 -1;42189 -1;42414 -1;34399 -1;40556 -1;40568 -1;42904 -1;42942 -1;42999 -1;43011 -1;43056 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11011 B12864.216;22817 B12864.234;27871 B12864.188;27917 B12864.235;29953 B12864.189;33129 B12864.219;33599 B12864.190;33636 B12864.220;34432 B12864.191;23920 B12864.236;33840 B12864.196;33852 B12864.237;37520 B12864.197;40348 B12864.223;40430 B12864.198;40447 B12864.224;40602 B12864.199;31519 B12864.250;39274 B12864.204;39288 B12864.239;41514 B12864.205;42065 B12864.227;42159 B12864.206;42189 B12864.228;42414 B12864.207;34399 B12864.240;40556 B12864.212;40568 B12864.241;42904 B12864.213;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-882061) 67108864, degreeTerms% "11008 1;11010 -1;22834 -1;27890 -1;27929 -1;29963 -1;33138 -1;33618 -1;33642 -1;34442 -1;23920 -1;33840 -1;33852 -1;37520 -1;40348 -1;40430 -1;40447 -1;40602 -1;31533 -1;39312 -1;39322 -1;41523 -1;42072 -1;42169 -1;42196 -1;42424 -1;34399 -1;40556 -1;40568 -1;42904 -1;42942 -1;42999 -1;43011 -1;43056 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11010 B12864.216;22834 B12864.249;27890 B12864.192;27929 B12864.247;29963 B12864.193;33138 B12864.221;33618 B12864.194;33642 B12864.222;34442 B12864.195;23920 B12864.236;33840 B12864.196;33852 B12864.237;37520 B12864.197;40348 B12864.223;40430 B12864.198;40447 B12864.224;40602 B12864.199;31533 B12864.244;39312 B12864.208;39322 B12864.245;41523 B12864.209;42072 B12864.229;42169 B12864.210;42196 B12864.230;42424 B12864.211;34399 B12864.240;40556 B12864.212;40568 B12864.241;42904 B12864.213;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11008 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-500449) 16777216, degreeTerms% "11008 1;11009 -1;30305 -1;35013 -1;35033 -1;35481 -1;35899 -1;36183 -1;36199 -1;36433 -1;31519 -1;39274 -1;39288 -1;41514 -1;42065 -1;42159 -1;42189 -1;42414 -1;31533 -1;39312 -1;39322 -1;41523 -1;42072 -1;42169 -1;42196 -1;42424 -1;34399 -1;40556 -1;40568 -1;42904 -1;42942 -1;42999 -1;43011 -1;43056 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11009 B12864.216;30305 B12864.242;35013 B12864.200;35033 B12864.243;35481 B12864.201;35899 B12864.225;36183 B12864.202;36199 B12864.226;36433 B12864.203;31519 B12864.250;39274 B12864.204;39288 B12864.239;41514 B12864.205;42065 B12864.227;42159 B12864.206;42189 B12864.228;42414 B12864.207;31533 B12864.244;39312 B12864.208;39322 B12864.245;41523 B12864.209;42072 B12864.229;42169 B12864.210;42196 B12864.230;42424 B12864.211;34399 B12864.240;40556 B12864.212;40568 B12864.241;42904 B12864.213;42942 B12864.231;42999 B12864.214;43011 B12864.232;43056 B12864.215"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5000813) 67108864, degreeTerms% "11015 1;11020 -1;19236 -1;20678 -1;21199 -1;21406 -1;27873 -1;29954 -1;33600 -1;34433 -1;27895 -1;29964 -1;33620 -1;34443 -1;33832 -1;37521 -1;40431 -1;40603 -1;35027 -1;35489 -1;36192 -1;36441 -1;39268 -1;41515 -1;42160 -1;42415 -1;39310 -1;41524 -1;42171 -1;42425 -1;40551 -1;42905 -1;43000 -1;43057 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11020 B12864.183;19236 B12864.184;20678 B12864.185;21199 B12864.186;21406 B12864.187;27873 B12864.188;29954 B12864.189;33600 B12864.190;34433 B12864.191;27895 B12864.192;29964 B12864.193;33620 B12864.194;34443 B12864.195;33832 B12864.196;37521 B12864.197;40431 B12864.198;40603 B12864.199;35027 B12864.200;35489 B12864.201;36192 B12864.202;36441 B12864.203;39268 B12864.204;41515 B12864.205;42160 B12864.206;42415 B12864.207;39310 B12864.208;41524 B12864.209;42171 B12864.210;42425 B12864.211;40551 B12864.212;42905 B12864.213;43000 B12864.214;43057 B12864.215"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5000813) 67108864, degreeTerms% "11015 1;11020 -1;19236 -1;20678 -1;21199 -1;21406 -1;27873 -1;29954 -1;33600 -1;34433 -1;27895 -1;29964 -1;33620 -1;34443 -1;33832 -1;37521 -1;40431 -1;40603 -1;35027 -1;35489 -1;36192 -1;36441 -1;39268 -1;41515 -1;42160 -1;42415 -1;39310 -1;41524 -1;42171 -1;42425 -1;40551 -1;42905 -1;43000 -1;43057 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-445183) 67108864, degreeTerms% "11015 1;11019 -1;20948 -1;21199 -2;21406 -1;33130 -1;33600 -2;34433 -1;33139 -1;33620 -2;34443 -1;40349 -1;40431 -2;40603 -1;35905 -1;36192 -2;36441 -1;42066 -1;42160 -2;42415 -1;42073 -1;42171 -2;42425 -1;42943 -1;43000 -2;43057 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11019 B12864.216;20948 B12864.217;21199 B12864.186;21199 B12864.218;21406 B12864.187;33130 B12864.219;33600 B12864.190;33600 B12864.220;34433 B12864.191;33139 B12864.221;33620 B12864.194;33620 B12864.222;34443 B12864.195;40349 B12864.223;40431 B12864.198;40431 B12864.224;40603 B12864.199;35905 B12864.225;36192 B12864.202;36192 B12864.226;36441 B12864.203;42066 B12864.227;42160 B12864.206;42160 B12864.228;42415 B12864.207;42073 B12864.248;42171 B12864.210;42171 B12864.230;42425 B12864.211;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (434095) 67108864, degreeTerms% "11015 1;11018 -1;22810 -1;27873 -2;29954 -1;33130 -1;33600 -2;34433 -1;23914 -1;33832 -2;37521 -1;40349 -1;40431 -2;40603 -1;31517 -1;39268 -2;41515 -1;42066 -1;42160 -2;42415 -1;34392 -1;40551 -2;42905 -1;42943 -1;43000 -2;43057 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11018 B12864.216;22810 B12864.234;27873 B12864.188;27873 B12864.235;29954 B12864.189;33130 B12864.219;33600 B12864.190;33600 B12864.220;34433 B12864.191;23914 B12864.236;33832 B12864.196;33832 B12864.237;37521 B12864.197;40349 B12864.223;40431 B12864.198;40431 B12864.224;40603 B12864.199;31517 B12864.238;39268 B12864.204;39268 B12864.239;41515 B12864.205;42066 B12864.227;42160 B12864.206;42160 B12864.228;42415 B12864.207;34392 B12864.240;40551 B12864.212;40551 B12864.241;42905 B12864.213;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1328193) 67108864, degreeTerms% "11015 1;11017 -1;22831 -1;27895 -2;29964 -1;33139 -1;33620 -2;34443 -1;23914 -1;33832 -2;37521 -1;40349 -1;40431 -2;40603 -1;31531 -1;39310 -2;41524 -1;42073 -1;42171 -2;42425 -1;34392 -1;40551 -2;42905 -1;42943 -1;43000 -2;43057 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11017 B12864.216;22831 B12864.249;27895 B12864.192;27895 B12864.247;29964 B12864.193;33139 B12864.221;33620 B12864.194;33620 B12864.222;34443 B12864.195;23914 B12864.236;33832 B12864.196;33832 B12864.237;37521 B12864.197;40349 B12864.223;40431 B12864.198;40431 B12864.224;40603 B12864.199;31531 B12864.244;39310 B12864.208;39310 B12864.245;41524 B12864.209;42073 B12864.248;42171 B12864.210;42171 B12864.230;42425 B12864.211;34392 B12864.240;40551 B12864.212;40551 B12864.241;42905 B12864.213;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11015 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-919875) 16777216, degreeTerms% "11015 1;11016 -1;30314 -1;35027 -2;35489 -1;35905 -1;36192 -2;36441 -1;31517 -1;39268 -2;41515 -1;42066 -1;42160 -2;42415 -1;31531 -1;39310 -2;41524 -1;42073 -1;42171 -2;42425 -1;34392 -1;40551 -2;42905 -1;42943 -1;43000 -2;43057 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11016 B12864.216;30314 B12864.242;35027 B12864.200;35027 B12864.243;35489 B12864.201;35905 B12864.225;36192 B12864.202;36192 B12864.226;36441 B12864.203;31517 B12864.238;39268 B12864.204;39268 B12864.239;41515 B12864.205;42066 B12864.227;42160 B12864.206;42160 B12864.228;42415 B12864.207;31531 B12864.244;39310 B12864.208;39310 B12864.245;41524 B12864.209;42073 B12864.248;42171 B12864.210;42171 B12864.230;42425 B12864.211;34392 B12864.240;40551 B12864.212;40551 B12864.241;42905 B12864.213;42943 B12864.231;43000 B12864.214;43000 B12864.232;43057 B12864.215"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4498829) 67108864, degreeTerms% "11021 1;11025 -1;19237 -1;20679 -1;21200 -1;21407 -1;27876 -1;29955 -2;33601 -1;34435 -2;27892 -1;33619 -1;33836 -1;37522 -1;40432 -1;40604 -1;35028 -1;35490 -1;36193 -1;36442 -1;39272 -1;41516 -2;42161 -1;42416 -2;39282 -1;42170 -1;40554 -1;42906 -1;43001 -1;43058 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11025 B12864.253;19237 B12864.184;20679 B12864.185;21200 B12864.186;21407 B12864.187;27876 B12864.188;29955 B12864.189;33601 B12864.190;34435 B12864.191;27892 B12864.192;29955 B12864.254;33619 B12864.194;34435 B12864.255;33836 B12864.196;37522 B12864.197;40432 B12864.198;40604 B12864.199;35028 B12864.200;35490 B12864.201;36193 B12864.202;36442 B12864.203;39272 B12864.204;41516 B12864.205;42161 B12864.206;42416 B12864.207;39282 B12864.208;41516 B12864.256;42170 B12864.210;42416 B12864.257;40554 B12864.212;42906 B12864.213;43001 B12864.214;43058 B12864.215"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4498829) 67108864, degreeTerms% "11021 1;11025 -1;19237 -1;20679 -1;21200 -1;21407 -1;27892 -1;29955 -2;33619 -1;34435 -2;27876 -1;33601 -1;33836 -1;37522 -1;40432 -1;40604 -1;35028 -1;35490 -1;36193 -1;36442 -1;39282 -1;41516 -2;42170 -1;42416 -2;39272 -1;42161 -1;40554 -1;42906 -1;43001 -1;43058 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11025 B12864.253;19237 B12864.184;20679 B12864.185;21200 B12864.186;21407 B12864.187;27876 B12864.188;29955 B12864.189;33601 B12864.190;34435 B12864.191;27892 B12864.192;29955 B12864.254;33619 B12864.194;34435 B12864.255;33836 B12864.196;37522 B12864.197;40432 B12864.198;40604 B12864.199;35028 B12864.200;35490 B12864.201;36193 B12864.202;36442 B12864.203;39272 B12864.204;41516 B12864.205;42161 B12864.206;42416 B12864.207;39282 B12864.208;41516 B12864.256;42170 B12864.210;42416 B12864.257;40554 B12864.212;42906 B12864.213;43001 B12864.214;43058 B12864.215"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-561433) 33554432, degreeTerms% "11021 1;11024 -1;20949 -1;21200 -2;21407 -1;33131 -2;33601 -2;33619 -2;34435 -2;40350 -1;40432 -2;40604 -1;35906 -1;36193 -2;36442 -1;42067 -2;42161 -2;42170 -2;42416 -2;42944 -1;43001 -2;43058 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11024 B12864.216;20949 B12864.217;21200 B12864.186;21200 B12864.258;21407 B12864.187;33131 B12864.219;33601 B12864.190;33619 B12864.220;34435 B12864.191;33131 B12864.259;33619 B12864.194;33601 B12864.222;34435 B12864.255;40350 B12864.223;40432 B12864.198;40432 B12864.260;40604 B12864.199;35906 B12864.225;36193 B12864.202;36193 B12864.261;36442 B12864.203;42067 B12864.252;42161 B12864.206;42170 B12864.228;42416 B12864.207;42067 B12864.262;42170 B12864.210;42161 B12864.230;42416 B12864.257;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1552341) 67108864, degreeTerms% "11021 1;11023 -1;22814 -1;27876 -1;27892 -1;29955 -1;33131 -1;33601 -1;33619 -1;34435 -1;23917 -1;33836 -2;37522 -1;40350 -1;40432 -2;40604 -1;31520 -1;39272 -1;39282 -1;41516 -1;42067 -1;42161 -1;42170 -1;42416 -1;34396 -1;40554 -2;42906 -1;42944 -1;43001 -2;43058 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11023 B12864.253;22814 B12864.234;27876 B12864.188;27892 B12864.235;29955 B12864.189;33131 B12864.219;33601 B12864.190;33619 B12864.220;34435 B12864.191;23917 B12864.236;33836 B12864.196;33836 B12864.264;37522 B12864.197;40350 B12864.223;40432 B12864.198;40432 B12864.260;40604 B12864.199;31520 B12864.238;39272 B12864.204;39282 B12864.239;41516 B12864.205;42067 B12864.252;42161 B12864.206;42170 B12864.228;42416 B12864.207;34396 B12864.240;40554 B12864.212;40554 B12864.265;42906 B12864.213;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1552341) 67108864, degreeTerms% "11021 1;11023 -1;22814 -1;27892 -1;27876 -1;29955 -1;33131 -1;33619 -1;33601 -1;34435 -1;23917 -1;33836 -2;37522 -1;40350 -1;40432 -2;40604 -1;31520 -1;39282 -1;39272 -1;41516 -1;42067 -1;42170 -1;42161 -1;42416 -1;34396 -1;40554 -2;42906 -1;42944 -1;43001 -2;43058 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11023 B12864.253;22814 B12864.234;27876 B12864.188;27892 B12864.235;29955 B12864.189;33131 B12864.219;33601 B12864.190;33619 B12864.220;34435 B12864.191;23917 B12864.236;33836 B12864.196;33836 B12864.264;37522 B12864.197;40350 B12864.223;40432 B12864.198;40432 B12864.260;40604 B12864.199;31520 B12864.238;39272 B12864.204;39282 B12864.239;41516 B12864.205;42067 B12864.252;42161 B12864.206;42170 B12864.228;42416 B12864.207;34396 B12864.240;40554 B12864.212;40554 B12864.265;42906 B12864.213;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11021 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1307623) 16777216, degreeTerms% "11021 1;11022 -1;30317 -1;35028 -2;35490 -1;35906 -1;36193 -2;36442 -1;31520 -2;39272 -2;39282 -2;41516 -2;42067 -2;42161 -2;42170 -2;42416 -2;34396 -1;40554 -2;42906 -1;42944 -1;43001 -2;43058 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11022 B12864.216;30317 B12864.242;35028 B12864.200;35028 B12864.266;35490 B12864.201;35906 B12864.225;36193 B12864.202;36193 B12864.261;36442 B12864.203;31520 B12864.238;39272 B12864.204;39282 B12864.239;41516 B12864.205;42067 B12864.252;42161 B12864.206;42170 B12864.228;42416 B12864.207;31520 B12864.267;39282 B12864.208;39272 B12864.245;41516 B12864.256;42067 B12864.262;42170 B12864.210;42161 B12864.230;42416 B12864.257;34396 B12864.240;40554 B12864.212;40554 B12864.265;42906 B12864.213;42944 B12864.231;43001 B12864.214;43001 B12864.263;43058 B12864.215"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5903521) 33554432, degreeTerms% "11026 1;11032 -1;19238 -1;20680 -1;21201 -1;21408 -1;27877 -1;29957 -1;33602 -1;34436 -1;27896 -1;29966 -1;33621 -1;34444 -1;33842 -1;37524 -1;40433 -1;40605 -1;35026 -1;35484 -1;36191 -1;36435 -1;39277 -1;41517 -1;42162 -1;42417 -1;39315 -1;41525 -1;42172 -1;42426 -1;40558 -1;42907 -1;43002 -1;43059 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11032 B12864.216;19238 B12864.184;20680 B12864.185;21201 B12864.186;21408 B12864.187;27877 B12864.188;29957 B12864.189;33602 B12864.190;34436 B12864.191;27896 B12864.192;29966 B12864.193;33621 B12864.194;34444 B12864.195;33842 B12864.196;37524 B12864.197;40433 B12864.198;40605 B12864.199;35026 B12864.200;35484 B12864.268;36191 B12864.202;36435 B12864.269;39277 B12864.204;41517 B12864.205;42162 B12864.206;42417 B12864.207;39315 B12864.208;41525 B12864.209;42172 B12864.210;42426 B12864.211;40558 B12864.212;42907 B12864.213;43002 B12864.214;43059 B12864.215"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-965323) 33554432, degreeTerms% "11026 1;11031 -1;19243 -1;20680 -1;21212 -1;21408 -1;27900 -1;29957 -1;33627 -1;34436 -1;27903 -1;29966 -1;33628 -1;34444 -1;33850 -1;37524 -1;40440 -1;40605 -1;35015 -1;35484 -1;36185 -1;36435 -1;39285 -1;41517 -1;42179 -1;42417 -1;39319 -1;41525 -1;42180 -1;42426 -1;40565 -1;42907 -1;43006 -1;43059 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11031 B12864.216;19243 B12864.246;20680 B12864.185;21212 B12864.218;21408 B12864.187;27900 B12864.235;29957 B12864.189;33627 B12864.220;34436 B12864.191;27903 B12864.247;29966 B12864.193;33628 B12864.222;34444 B12864.195;33850 B12864.237;37524 B12864.197;40440 B12864.224;40605 B12864.199;35015 B12864.243;35484 B12864.268;36185 B12864.226;36435 B12864.269;39285 B12864.239;41517 B12864.205;42179 B12864.228;42417 B12864.207;39319 B12864.245;41525 B12864.209;42180 B12864.230;42426 B12864.211;40565 B12864.241;42907 B12864.213;43006 B12864.232;43059 B12864.215"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1141779) 67108864, degreeTerms% "11026 1;11030 -1;20950 -1;21201 -1;21212 -1;21408 -1;33132 -1;33602 -1;33627 -1;34436 -1;33140 -1;33621 -1;33628 -1;34444 -1;40351 -1;40433 -1;40440 -1;40605 -1;35901 -1;36191 -1;36185 -1;36435 -1;42067 -1;42162 -1;42179 -1;42417 -1;42074 -1;42172 -1;42180 -1;42426 -1;42945 -1;43002 -1;43006 -1;43059 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11030 B12864.216;20950 B12864.217;21201 B12864.186;21212 B12864.218;21408 B12864.187;33132 B12864.219;33602 B12864.190;33627 B12864.220;34436 B12864.191;33140 B12864.221;33621 B12864.194;33628 B12864.222;34444 B12864.195;40351 B12864.223;40433 B12864.198;40440 B12864.224;40605 B12864.199;35901 B12864.270;36191 B12864.202;36185 B12864.226;36435 B12864.269;42067 B12864.227;42162 B12864.206;42179 B12864.228;42417 B12864.207;42074 B12864.248;42172 B12864.210;42180 B12864.230;42426 B12864.211;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-307917) 33554432, degreeTerms% "11026 1;11029 -1;22818 -1;27877 -1;27900 -1;29957 -1;33132 -1;33602 -1;33627 -1;34436 -1;23921 -1;33842 -1;33850 -1;37524 -1;40351 -1;40433 -1;40440 -1;40605 -1;31520 -1;39277 -1;39285 -1;41517 -1;42067 -1;42162 -1;42179 -1;42417 -1;34400 -1;40558 -1;40565 -1;42907 -1;42945 -1;43002 -1;43006 -1;43059 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11029 B12864.216;22818 B12864.234;27877 B12864.188;27900 B12864.235;29957 B12864.189;33132 B12864.219;33602 B12864.190;33627 B12864.220;34436 B12864.191;23921 B12864.236;33842 B12864.196;33850 B12864.237;37524 B12864.197;40351 B12864.223;40433 B12864.198;40440 B12864.224;40605 B12864.199;31520 B12864.250;39277 B12864.204;39285 B12864.239;41517 B12864.205;42067 B12864.227;42162 B12864.206;42179 B12864.228;42417 B12864.207;34400 B12864.240;40558 B12864.212;40565 B12864.241;42907 B12864.213;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-17505) 1048576, degreeTerms% "11026 1;11028 -1;22835 -1;27896 -1;27903 -1;29966 -1;33140 -1;33621 -1;33628 -1;34444 -1;23921 -1;33842 -1;33850 -1;37524 -1;40351 -1;40433 -1;40440 -1;40605 -1;31534 -1;39315 -1;39319 -1;41525 -1;42074 -1;42172 -1;42180 -1;42426 -1;34400 -1;40558 -1;40565 -1;42907 -1;42945 -1;43002 -1;43006 -1;43059 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11028 B12864.216;22835 B12864.249;27896 B12864.192;27903 B12864.247;29966 B12864.193;33140 B12864.221;33621 B12864.194;33628 B12864.222;34444 B12864.195;23921 B12864.236;33842 B12864.196;33850 B12864.237;37524 B12864.197;40351 B12864.223;40433 B12864.198;40440 B12864.224;40605 B12864.199;31534 B12864.244;39315 B12864.208;39319 B12864.245;41525 B12864.209;42074 B12864.248;42172 B12864.210;42180 B12864.230;42426 B12864.211;34400 B12864.240;40558 B12864.212;40565 B12864.241;42907 B12864.213;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11026 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-526575) 4194304, degreeTerms% "11026 1;11027 -1;30306 -1;35026 -1;35015 -1;35484 -1;35901 -1;36191 -1;36185 -1;36435 -1;31520 -1;39277 -1;39285 -1;41517 -1;42067 -1;42162 -1;42179 -1;42417 -1;31534 -1;39315 -1;39319 -1;41525 -1;42074 -1;42172 -1;42180 -1;42426 -1;34400 -1;40558 -1;40565 -1;42907 -1;42945 -1;43002 -1;43006 -1;43059 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11027 B12864.216;30306 B12864.271;35026 B12864.200;35015 B12864.243;35484 B12864.268;35901 B12864.270;36191 B12864.202;36185 B12864.226;36435 B12864.269;31520 B12864.250;39277 B12864.204;39285 B12864.239;41517 B12864.205;42067 B12864.227;42162 B12864.206;42179 B12864.228;42417 B12864.207;31534 B12864.244;39315 B12864.208;39319 B12864.245;41525 B12864.209;42074 B12864.248;42172 B12864.210;42180 B12864.230;42426 B12864.211;34400 B12864.240;40558 B12864.212;40565 B12864.241;42907 B12864.213;42945 B12864.231;43002 B12864.214;43006 B12864.232;43059 B12864.215"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨2013, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11033 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3559847) 67108864, degreeTerms% "11033 1;11039 -1;19239 -1;20681 -1;21202 -1;21409 -1;27874 -1;29958 -1;33603 -1;34437 -1;27897 -1;29969 -1;33624 -1;34446 -1;33834 -1;37526 -1;40437 -1;40609 -1;35029 -1;35491 -1;36195 -1;36444 -1;39270 -1;41520 -1;42166 -1;42421 -1;39311 -1;41529 -1;42177 -1;42431 -1;40552 -1;42908 -1;43003 -1;43060 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11039 B12864.216;19239 B12864.184;20681 B12864.185;21202 B12864.186;21409 B12864.187;27874 B12864.188;29958 B12864.189;33603 B12864.190;34437 B12864.191;27897 B12864.192;29969 B12864.193;33624 B12864.194;34446 B12864.195;33834 B12864.196;37526 B12864.197;40437 B12864.198;40609 B12864.199;35029 B12864.200;35491 B12864.201;36195 B12864.202;36444 B12864.203;39270 B12864.204;41520 B12864.205;42166 B12864.206;42421 B12864.207;39311 B12864.208;41529 B12864.209;42177 B12864.210;42431 B12864.211;40552 B12864.212;42908 B12864.213;43003 B12864.214;43060 B12864.215"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02013.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13040
end
