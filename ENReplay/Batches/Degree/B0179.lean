module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11328
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P039
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-71757) 16777216, degreeTerms% "03657 1;03663 -1;09367 -1;11615 -1;11614 -1;11910 -1;14112 -2;15269 -2;15268 -2;15707 -2;15573 -1;15826 -1;15825 -1;15894 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03663 B11328.133;09367 B11328.150;11614 B11328.135;11615 B11328.151;11910 B11328.137;14112 B11328.152;15268 B11328.139;15269 B11328.153;15707 B11328.141;14112 B11328.154;15268 B11328.143;15269 B11328.155;15707 B11328.145;15573 B11328.156;15825 B11328.228;15826 B11328.157;15894 B11328.149"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-68193) 33554432, degreeTerms% "03657 1;03660 -1;09385 -1;11659 -1;11614 -1;11910 -1;14153 -2;15319 -2;15268 -2;15707 -2;15605 -1;15852 -1;15825 -1;15894 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03660 B11328.133;09385 B11328.134;11614 B11328.135;11659 B11328.136;11910 B11328.137;14153 B11328.138;15268 B11328.139;15319 B11328.140;15707 B11328.141;14153 B11328.142;15268 B11328.143;15319 B11328.144;15707 B11328.145;15605 B11328.146;15825 B11328.228;15852 B11328.148;15894 B11328.149"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03657 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-95695) 16777216, degreeTerms% "03657 1;03658 -1;12207 -1;14156 -1;14112 -1;15269 -1;14153 -1;15319 -1;15268 -1;15707 -1;14396 -1;15608 -1;15573 -1;15826 -1;15605 -1;15852 -1;15825 -1;15894 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03658 B11328.162;12207 B11328.163;14112 B11328.152;14153 B11328.138;15268 B11328.139;14156 B11328.159;15269 B11328.153;15319 B11328.140;15707 B11328.141;14396 B11328.164;15573 B11328.156;15605 B11328.146;15825 B11328.228;15608 B11328.161;15826 B11328.157;15852 B11328.148;15894 B11328.149"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-95695) 16777216, degreeTerms% "03657 1;03658 -1;12207 -1;14156 -1;14112 -1;15269 -1;14153 -1;15319 -1;15268 -1;15707 -1;14396 -1;15608 -1;15573 -1;15826 -1;15605 -1;15852 -1;15825 -1;15894 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-330491) 33554432, degreeTerms% "09382 1;09387 -1;17899 -1;19849 -1;19857 -1;21072 -1;23135 -2;27243 -2;27252 -2;31251 -2;30727 -1;36987 -1;36993 -1;38110 -1;34838 -1;35399 -1;35408 -1;36099 -1;38678 -2;39718 -2;39730 -2;40285 -2;40518 -1;40776 -1;40785 -1;40878 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09387 B11328.150;17899 B11328.165;19849 B11328.166;19857 B11328.167;21072 B11328.168;23135 B11328.169;27243 B11328.170;27252 B11328.171;31251 B11328.172;23135 B11328.173;27243 B11328.174;27252 B11328.175;31251 B11328.176;30727 B11328.177;36987 B11328.230;36993 B11328.179;38110 B11328.180;34838 B11328.181;35399 B11328.182;35408 B11328.183;36099 B11328.184;38678 B11328.185;39718 B11328.186;39730 B11328.187;40285 B11328.188;38678 B11328.189;39718 B11328.190;39730 B11328.191;40285 B11328.192;40518 B11328.193;40776 B11328.194;40785 B11328.195;40878 B11328.196"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-52849) 8388608, degreeTerms% "09382 1;09386 -1;19356 -1;19849 -1;20999 -1;21072 -1;26911 -2;27243 -2;31100 -2;31251 -2;36914 -1;36987 -1;38069 -1;38110 -1;35220 -1;35399 -1;35964 -1;36099 -1;39613 -2;39718 -2;40209 -2;40285 -2;40700 -1;40776 -1;40842 -1;40878 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09386 B11328.150;19356 B11328.240;19849 B11328.166;20999 B11328.198;21072 B11328.168;26911 B11328.199;27243 B11328.170;31100 B11328.200;31251 B11328.172;26911 B11328.201;27243 B11328.174;31100 B11328.202;31251 B11328.176;36914 B11328.203;36987 B11328.230;38069 B11328.204;38110 B11328.180;35220 B11328.241;35399 B11328.182;35964 B11328.206;36099 B11328.184;39613 B11328.207;39718 B11328.186;40209 B11328.208;40285 B11328.188;39613 B11328.209;39718 B11328.190;40209 B11328.210;40285 B11328.192;40700 B11328.211;40776 B11328.194;40842 B11328.212;40878 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-246305) 67108864, degreeTerms% "09382 1;09385 -1;19363 -1;19857 -1;20999 -1;21072 -1;26932 -2;27252 -2;31100 -2;31251 -2;36933 -1;36993 -1;38069 -1;38110 -1;35228 -1;35408 -1;35964 -1;36099 -1;39625 -2;39730 -2;40209 -2;40285 -2;40709 -1;40785 -1;40842 -1;40878 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09385 B11328.150;19363 B11328.213;19857 B11328.167;20999 B11328.198;21072 B11328.168;26932 B11328.214;27252 B11328.171;31100 B11328.200;31251 B11328.172;26932 B11328.215;27252 B11328.175;31100 B11328.202;31251 B11328.176;36933 B11328.216;36993 B11328.179;38069 B11328.204;38110 B11328.180;35228 B11328.217;35408 B11328.183;35964 B11328.206;36099 B11328.184;39625 B11328.218;39730 B11328.187;40209 B11328.208;40285 B11328.188;39625 B11328.219;39730 B11328.191;40209 B11328.210;40285 B11328.192;40709 B11328.220;40785 B11328.195;40842 B11328.212;40878 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (10807) 67108864, degreeTerms% "09382 1;09384 -1;22627 -1;23135 -1;26911 -1;27243 -1;26932 -1;27252 -1;31100 -1;31251 -1;30381 -1;30727 -1;36914 -1;36987 -1;36933 -1;36993 -1;38069 -1;38110 -1;38617 -1;38678 -1;39613 -1;39718 -1;39625 -1;39730 -1;40209 -1;40285 -1;40472 -1;40518 -1;40700 -1;40776 -1;40709 -1;40785 -1;40842 -1;40878 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09384 B11328.221;22627 B11328.222;23135 B11328.169;26911 B11328.199;27243 B11328.170;26932 B11328.214;27252 B11328.171;31100 B11328.200;31251 B11328.172;30381 B11328.223;30727 B11328.177;36914 B11328.203;36987 B11328.230;36933 B11328.216;36993 B11328.179;38069 B11328.204;38110 B11328.180;38617 B11328.224;38678 B11328.185;39613 B11328.207;39718 B11328.186;39625 B11328.218;39730 B11328.187;40209 B11328.208;40285 B11328.188;40472 B11328.225;40518 B11328.193;40700 B11328.211;40776 B11328.194;40709 B11328.220;40785 B11328.195;40842 B11328.212;40878 B11328.196"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (10807) 67108864, degreeTerms% "09382 1;09384 -1;22627 -1;23135 -1;26911 -1;27243 -1;26932 -1;27252 -1;31100 -1;31251 -1;30381 -1;30727 -1;36914 -1;36987 -1;36933 -1;36993 -1;38069 -1;38110 -1;38617 -1;38678 -1;39613 -1;39718 -1;39625 -1;39730 -1;40209 -1;40285 -1;40472 -1;40518 -1;40700 -1;40776 -1;40709 -1;40785 -1;40842 -1;40878 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09382 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-930017) 67108864, degreeTerms% "09382 1;09383 -1;34754 -1;34838 -1;35220 -1;35399 -1;35228 -1;35408 -1;35964 -1;36099 -1;38617 -2;38678 -2;39613 -2;39718 -2;39625 -2;39730 -2;40209 -2;40285 -2;40472 -1;40518 -1;40700 -1;40776 -1;40709 -1;40785 -1;40842 -1;40878 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09383 B11328.150;34754 B11328.226;34838 B11328.181;35220 B11328.241;35399 B11328.182;35228 B11328.217;35408 B11328.183;35964 B11328.206;36099 B11328.184;38617 B11328.224;38678 B11328.185;39613 B11328.207;39718 B11328.186;39625 B11328.218;39730 B11328.187;40209 B11328.208;40285 B11328.188;38617 B11328.227;38678 B11328.189;39613 B11328.209;39718 B11328.190;39625 B11328.219;39730 B11328.191;40209 B11328.210;40285 B11328.192;40472 B11328.225;40518 B11328.193;40700 B11328.211;40776 B11328.194;40709 B11328.220;40785 B11328.195;40842 B11328.212;40878 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1425395) 67108864, degreeTerms% "03675 1;03679 -1;09394 -1;11622 -1;11679 -1;11916 -1;14135 -1;15269 -1;15344 -1;15714 -1;14163 -1;15276 -1;15351 -1;15720 -1;15588 -1;15826 -1;15867 -1;15900 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03679 B11328.133;09394 B11328.134;11622 B11328.135;11679 B11328.136;11916 B11328.137;14135 B11328.138;15269 B11328.232;15344 B11328.140;15714 B11328.141;14163 B11328.142;15276 B11328.233;15351 B11328.144;15720 B11328.145;15588 B11328.146;15826 B11328.147;15867 B11328.148;15900 B11328.149"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1052987) 67108864, degreeTerms% "03675 1;03684 -1;09374 -1;11622 -1;11646 -1;11916 -1;14061 -1;15269 -1;15297 -1;15714 -1;14119 -1;15276 -1;15311 -1;15720 -1;15523 -1;15826 -1;15845 -1;15900 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03684 B11328.133;09374 B11328.150;11622 B11328.135;11646 B11328.151;11916 B11328.137;14061 B11328.152;15269 B11328.232;15297 B11328.242;15714 B11328.141;14119 B11328.154;15276 B11328.233;15311 B11328.155;15720 B11328.145;15523 B11328.156;15826 B11328.147;15845 B11328.234;15900 B11328.149"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-401227) 33554432, degreeTerms% "03675 1;03678 -1;09465 -1;11679 -1;11646 -1;11916 -1;14264 -1;15344 -1;15297 -1;15714 -1;14310 -1;15351 -1;15311 -1;15720 -1;15672 -1;15867 -1;15845 -1;15900 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03678 B11328.133;09465 B11328.158;11646 B11328.151;11679 B11328.136;11916 B11328.137;14264 B11328.159;15297 B11328.242;15344 B11328.140;15714 B11328.141;14310 B11328.160;15311 B11328.155;15351 B11328.144;15720 B11328.145;15672 B11328.161;15845 B11328.234;15867 B11328.148;15900 B11328.149"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-27935) 2097152, degreeTerms% "03675 1;03677 -1;12159 -1;14135 -1;14061 -1;15269 -1;14264 -1;15344 -1;15297 -1;15714 -1;14364 -1;15588 -1;15523 -1;15826 -1;15672 -1;15867 -1;15845 -1;15900 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03677 B11328.133;12159 B11328.163;14061 B11328.152;14135 B11328.138;15269 B11328.232;14264 B11328.159;15297 B11328.242;15344 B11328.140;15714 B11328.141;14364 B11328.164;15523 B11328.156;15588 B11328.146;15826 B11328.147;15672 B11328.161;15845 B11328.234;15867 B11328.148;15900 B11328.149"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03675 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-406043) 33554432, degreeTerms% "03675 1;03676 -1;12214 -1;14163 -1;14119 -1;15276 -1;14310 -1;15351 -1;15311 -1;15720 -1;14364 -1;15588 -1;15523 -1;15826 -1;15672 -1;15867 -1;15845 -1;15900 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03676 B11328.133;12214 B11328.235;14119 B11328.154;14163 B11328.142;15276 B11328.233;14310 B11328.160;15311 B11328.155;15351 B11328.144;15720 B11328.145;14364 B11328.164;15523 B11328.156;15588 B11328.146;15826 B11328.147;15672 B11328.161;15845 B11328.234;15867 B11328.148;15900 B11328.149"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-269479) 67108864, degreeTerms% "09388 1;09394 -1;17900 -1;19850 -1;19860 -1;21073 -1;23132 -1;27243 -1;27256 -1;31252 -1;23136 -1;27244 -1;27257 -1;31253 -1;30724 -1;36987 -1;36996 -1;38111 -1;34839 -1;35401 -1;35411 -1;36101 -1;38679 -1;39719 -1;39733 -1;40286 -1;38680 -1;39720 -1;39734 -1;40287 -1;40519 -1;40777 -1;40787 -1;40879 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09394 B11328.150;17900 B11328.165;19850 B11328.166;19860 B11328.167;21073 B11328.168;23132 B11328.169;27243 B11328.236;27256 B11328.171;31252 B11328.172;23136 B11328.173;27244 B11328.237;27257 B11328.175;31253 B11328.176;30724 B11328.177;36987 B11328.178;36996 B11328.179;38111 B11328.180;34839 B11328.181;35401 B11328.182;35411 B11328.183;36101 B11328.184;38679 B11328.185;39719 B11328.186;39733 B11328.187;40286 B11328.188;38680 B11328.189;39720 B11328.190;39734 B11328.191;40287 B11328.192;40519 B11328.193;40777 B11328.194;40787 B11328.195;40879 B11328.196"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (458259) 67108864, degreeTerms% "09388 1;09393 -1;19357 -1;19850 -1;21000 -1;21073 -1;26910 -1;27243 -1;31101 -1;31252 -1;26912 -1;27244 -1;31103 -1;31253 -1;36913 -1;36987 -1;38071 -1;38111 -1;35222 -1;35401 -1;35966 -1;36101 -1;39614 -1;39719 -1;40210 -1;40286 -1;39615 -1;39720 -1;40211 -1;40287 -1;40701 -1;40777 -1;40843 -1;40879 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09393 B11328.150;19357 B11328.240;19850 B11328.166;21000 B11328.198;21073 B11328.168;26910 B11328.199;27243 B11328.236;31101 B11328.200;31252 B11328.172;26912 B11328.201;27244 B11328.237;31103 B11328.202;31253 B11328.176;36913 B11328.203;36987 B11328.178;38071 B11328.204;38111 B11328.180;35222 B11328.241;35401 B11328.182;35966 B11328.206;36101 B11328.184;39614 B11328.207;39719 B11328.186;40210 B11328.208;40286 B11328.188;39615 B11328.209;39720 B11328.190;40211 B11328.210;40287 B11328.192;40701 B11328.211;40777 B11328.194;40843 B11328.212;40879 B11328.196"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-28519) 33554432, degreeTerms% "09388 1;09392 -1;19366 -1;19860 -1;21000 -1;21073 -1;26935 -1;27256 -1;31101 -1;31252 -1;26937 -1;27257 -1;31103 -1;31253 -1;36935 -1;36996 -1;38071 -1;38111 -1;35231 -1;35411 -1;35966 -1;36101 -1;39628 -1;39733 -1;40210 -1;40286 -1;39629 -1;39734 -1;40211 -1;40287 -1;40711 -1;40787 -1;40843 -1;40879 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09392 B11328.150;19366 B11328.213;19860 B11328.167;21000 B11328.198;21073 B11328.168;26935 B11328.214;27256 B11328.171;31101 B11328.200;31252 B11328.172;26937 B11328.215;27257 B11328.175;31103 B11328.202;31253 B11328.176;36935 B11328.216;36996 B11328.179;38071 B11328.204;38111 B11328.180;35231 B11328.217;35411 B11328.183;35966 B11328.206;36101 B11328.184;39628 B11328.218;39733 B11328.187;40210 B11328.208;40286 B11328.188;39629 B11328.219;39734 B11328.191;40211 B11328.210;40287 B11328.192;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-201871) 67108864, degreeTerms% "09388 1;09391 -1;22624 -1;23132 -1;26910 -1;27243 -1;26935 -1;27256 -1;31101 -1;31252 -1;30378 -1;30724 -1;36913 -1;36987 -1;36935 -1;36996 -1;38071 -1;38111 -1;38618 -1;38679 -1;39614 -1;39719 -1;39628 -1;39733 -1;40210 -1;40286 -1;40473 -1;40519 -1;40701 -1;40777 -1;40711 -1;40787 -1;40843 -1;40879 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09391 B11328.150;22624 B11328.222;23132 B11328.169;26910 B11328.199;27243 B11328.236;26935 B11328.214;27256 B11328.171;31101 B11328.200;31252 B11328.172;30378 B11328.223;30724 B11328.177;36913 B11328.203;36987 B11328.178;36935 B11328.216;36996 B11328.179;38071 B11328.204;38111 B11328.180;38618 B11328.224;38679 B11328.185;39614 B11328.207;39719 B11328.186;39628 B11328.218;39733 B11328.187;40210 B11328.208;40286 B11328.188;40473 B11328.225;40519 B11328.193;40701 B11328.211;40777 B11328.194;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (236433) 33554432, degreeTerms% "09388 1;09390 -1;22628 -1;23136 -1;26912 -1;27244 -1;26937 -1;27257 -1;31103 -1;31253 -1;30378 -1;30724 -1;36913 -1;36987 -1;36935 -1;36996 -1;38071 -1;38111 -1;38619 -1;38680 -1;39615 -1;39720 -1;39629 -1;39734 -1;40211 -1;40287 -1;40473 -1;40519 -1;40701 -1;40777 -1;40711 -1;40787 -1;40843 -1;40879 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09390 B11328.150;22628 B11328.239;23136 B11328.173;26912 B11328.201;27244 B11328.237;26937 B11328.215;27257 B11328.175;31103 B11328.202;31253 B11328.176;30378 B11328.223;30724 B11328.177;36913 B11328.203;36987 B11328.178;36935 B11328.216;36996 B11328.179;38071 B11328.204;38111 B11328.180;38619 B11328.227;38680 B11328.189;39615 B11328.209;39720 B11328.190;39629 B11328.219;39734 B11328.191;40211 B11328.210;40287 B11328.192;40473 B11328.225;40519 B11328.193;40701 B11328.211;40777 B11328.194;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09388 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (719) 67108864, degreeTerms% "09388 1;09389 -1;34755 -1;34839 -1;35222 -1;35401 -1;35231 -1;35411 -1;35966 -1;36101 -1;38618 -1;38679 -1;39614 -1;39719 -1;39628 -1;39733 -1;40210 -1;40286 -1;38619 -1;38680 -1;39615 -1;39720 -1;39629 -1;39734 -1;40211 -1;40287 -1;40473 -1;40519 -1;40701 -1;40777 -1;40711 -1;40787 -1;40843 -1;40879 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09389 B11328.150;34755 B11328.226;34839 B11328.181;35222 B11328.241;35401 B11328.182;35231 B11328.217;35411 B11328.183;35966 B11328.206;36101 B11328.184;38618 B11328.224;38679 B11328.185;39614 B11328.207;39719 B11328.186;39628 B11328.218;39733 B11328.187;40210 B11328.208;40286 B11328.188;38619 B11328.227;38680 B11328.189;39615 B11328.209;39720 B11328.190;39629 B11328.219;39734 B11328.191;40211 B11328.210;40287 B11328.192;40473 B11328.225;40519 B11328.193;40701 B11328.211;40777 B11328.194;40711 B11328.220;40787 B11328.195;40843 B11328.212;40879 B11328.196"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3362275) 67108864, degreeTerms% "03696 1;03700 -1;09401 -1;11635 -1;11666 -1;11922 -1;14142 -1;15281 -1;15323 -1;15727 -1;14170 -1;15287 -1;15337 -1;15732 -1;15595 -1;15831 -1;15860 -1;15910 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03700 B11328.133;09401 B11328.134;11635 B11328.135;11666 B11328.136;11922 B11328.137;14142 B11328.138;15281 B11328.139;15323 B11328.243;15727 B11328.141;14170 B11328.142;15287 B11328.143;15337 B11328.144;15732 B11328.145;15595 B11328.146;15831 B11328.147;15860 B11328.244;15910 B11328.149"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4116219) 67108864, degreeTerms% "03696 1;03701 -1;09400 -1;11635 -1;11664 -1;11922 -1;14140 -1;15281 -1;15322 -1;15727 -1;14168 -1;15287 -1;15335 -1;15732 -1;15592 -1;15831 -1;15859 -1;15910 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03701 B11328.133;09400 B11328.150;11635 B11328.135;11664 B11328.151;11922 B11328.137;14140 B11328.152;15281 B11328.139;15322 B11328.245;15727 B11328.141;14168 B11328.154;15287 B11328.143;15335 B11328.155;15732 B11328.145;15592 B11328.156;15831 B11328.147;15859 B11328.246;15910 B11328.149"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-171689) 16777216, degreeTerms% "03696 1;03699 -1;09423 -1;11666 -1;11664 -1;11922 -1;14092 -1;15323 -1;15322 -1;15727 -1;14199 -1;15337 -1;15335 -1;15732 -1;15561 -1;15860 -1;15859 -1;15910 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03699 B11328.133;09423 B11328.158;11664 B11328.151;11666 B11328.136;11922 B11328.137;14092 B11328.159;15322 B11328.245;15323 B11328.243;15727 B11328.141;14199 B11328.160;15335 B11328.155;15337 B11328.144;15732 B11328.145;15561 B11328.161;15859 B11328.246;15860 B11328.244;15910 B11328.149"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-765079) 67108864, degreeTerms% "03696 1;03698 -1;12171 -1;14142 -1;14140 -1;15281 -1;14092 -1;15323 -1;15322 -1;15727 -1;14370 -1;15595 -1;15592 -1;15831 -1;15561 -1;15860 -1;15859 -1;15910 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03698 B11328.133;12171 B11328.247;14140 B11328.152;14142 B11328.138;15281 B11328.139;14092 B11328.159;15322 B11328.245;15323 B11328.243;15727 B11328.141;14370 B11328.248;15592 B11328.156;15595 B11328.146;15831 B11328.147;15561 B11328.161;15859 B11328.246;15860 B11328.244;15910 B11328.149"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03696 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-29309) 2097152, degreeTerms% "03696 1;03697 -1;12221 -1;14170 -1;14168 -1;15287 -1;14199 -1;15337 -1;15335 -1;15732 -1;14370 -1;15595 -1;15592 -1;15831 -1;15561 -1;15860 -1;15859 -1;15910 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03697 B11328.133;12221 B11328.235;14168 B11328.154;14170 B11328.142;15287 B11328.143;14199 B11328.160;15335 B11328.155;15337 B11328.144;15732 B11328.145;14370 B11328.248;15592 B11328.156;15595 B11328.146;15831 B11328.147;15561 B11328.161;15859 B11328.246;15860 B11328.244;15910 B11328.149"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-26743) 4194304, degreeTerms% "09395 1;09401 -1;17901 -1;19852 -1;19858 -1;21074 -1;23133 -1;27245 -1;27253 -1;31254 -1;23137 -1;27246 -1;27255 -1;31255 -1;30725 -1;36988 -1;36995 -1;38113 -1;34840 -1;35402 -1;35410 -1;36103 -1;38681 -1;39721 -1;39731 -1;40288 -1;38682 -1;39722 -1;39732 -1;40289 -1;40520 -1;40778 -1;40786 -1;40880 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09401 B11328.150;17901 B11328.165;19852 B11328.166;19858 B11328.167;21074 B11328.168;23133 B11328.169;27245 B11328.170;27253 B11328.171;31254 B11328.172;23137 B11328.173;27246 B11328.174;27255 B11328.175;31255 B11328.176;30725 B11328.177;36988 B11328.178;36995 B11328.179;38113 B11328.180;34840 B11328.181;35402 B11328.182;35410 B11328.183;36103 B11328.184;38681 B11328.185;39721 B11328.186;39731 B11328.187;40288 B11328.188;38682 B11328.189;39722 B11328.190;39732 B11328.191;40289 B11328.192;40520 B11328.193;40778 B11328.194;40786 B11328.195;40880 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1103811) 67108864, degreeTerms% "09395 1;09400 -1;19359 -1;19852 -1;21002 -1;21074 -1;26914 -1;27245 -1;31104 -1;31254 -1;26916 -1;27246 -1;31106 -1;31255 -1;36916 -1;36988 -1;38073 -1;38113 -1;35223 -1;35402 -1;35968 -1;36103 -1;39616 -1;39721 -1;40212 -1;40288 -1;39617 -1;39722 -1;40213 -1;40289 -1;40702 -1;40778 -1;40844 -1;40880 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09400 B11328.150;19359 B11328.197;19852 B11328.166;21002 B11328.198;21074 B11328.168;26914 B11328.199;27245 B11328.170;31104 B11328.200;31254 B11328.172;26916 B11328.201;27246 B11328.174;31106 B11328.202;31255 B11328.176;36916 B11328.203;36988 B11328.178;38073 B11328.204;38113 B11328.180;35223 B11328.205;35402 B11328.182;35968 B11328.206;36103 B11328.184;39616 B11328.207;39721 B11328.186;40212 B11328.208;40288 B11328.188;39617 B11328.209;39722 B11328.190;40213 B11328.210;40289 B11328.192;40702 B11328.211;40778 B11328.194;40844 B11328.212;40880 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-596473) 67108864, degreeTerms% "09395 1;09399 -1;19364 -1;19858 -1;21002 -1;21074 -1;26931 -1;27253 -1;31104 -1;31254 -1;26933 -1;27255 -1;31106 -1;31255 -1;36932 -1;36995 -1;38073 -1;38113 -1;35230 -1;35410 -1;35968 -1;36103 -1;39626 -1;39731 -1;40212 -1;40288 -1;39627 -1;39732 -1;40213 -1;40289 -1;40710 -1;40786 -1;40844 -1;40880 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09399 B11328.150;19364 B11328.213;19858 B11328.167;21002 B11328.198;21074 B11328.168;26931 B11328.214;27253 B11328.171;31104 B11328.200;31254 B11328.172;26933 B11328.215;27255 B11328.175;31106 B11328.202;31255 B11328.176;36932 B11328.216;36995 B11328.179;38073 B11328.204;38113 B11328.180;35230 B11328.217;35410 B11328.183;35968 B11328.206;36103 B11328.184;39626 B11328.218;39731 B11328.187;40212 B11328.208;40288 B11328.188;39627 B11328.219;39732 B11328.191;40213 B11328.210;40289 B11328.192;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-301715) 33554432, degreeTerms% "09395 1;09398 -1;22625 -1;23133 -1;26914 -1;27245 -1;26931 -1;27253 -1;31104 -1;31254 -1;30379 -1;30725 -1;36916 -1;36988 -1;36932 -1;36995 -1;38073 -1;38113 -1;38620 -1;38681 -1;39616 -1;39721 -1;39626 -1;39731 -1;40212 -1;40288 -1;40474 -1;40520 -1;40702 -1;40778 -1;40710 -1;40786 -1;40844 -1;40880 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09398 B11328.150;22625 B11328.222;23133 B11328.169;26914 B11328.199;27245 B11328.170;26931 B11328.214;27253 B11328.171;31104 B11328.200;31254 B11328.172;30379 B11328.223;30725 B11328.177;36916 B11328.203;36988 B11328.178;36932 B11328.216;36995 B11328.179;38073 B11328.204;38113 B11328.180;38620 B11328.224;38681 B11328.185;39616 B11328.207;39721 B11328.186;39626 B11328.218;39731 B11328.187;40212 B11328.208;40288 B11328.188;40474 B11328.225;40520 B11328.193;40702 B11328.211;40778 B11328.194;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-331421) 33554432, degreeTerms% "09395 1;09397 -1;22629 -1;23137 -1;26916 -1;27246 -1;26933 -1;27255 -1;31106 -1;31255 -1;30379 -1;30725 -1;36916 -1;36988 -1;36932 -1;36995 -1;38073 -1;38113 -1;38621 -1;38682 -1;39617 -1;39722 -1;39627 -1;39732 -1;40213 -1;40289 -1;40474 -1;40520 -1;40702 -1;40778 -1;40710 -1;40786 -1;40844 -1;40880 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09397 B11328.150;22629 B11328.239;23137 B11328.173;26916 B11328.201;27246 B11328.174;26933 B11328.215;27255 B11328.175;31106 B11328.202;31255 B11328.176;30379 B11328.223;30725 B11328.177;36916 B11328.203;36988 B11328.178;36932 B11328.216;36995 B11328.179;38073 B11328.204;38113 B11328.180;38621 B11328.227;38682 B11328.189;39617 B11328.209;39722 B11328.190;39627 B11328.219;39732 B11328.191;40213 B11328.210;40289 B11328.192;40474 B11328.225;40520 B11328.193;40702 B11328.211;40778 B11328.194;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09395 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2595) 8388608, degreeTerms% "09395 1;09396 -1;34756 -1;34840 -1;35223 -1;35402 -1;35230 -1;35410 -1;35968 -1;36103 -1;38620 -1;38681 -1;39616 -1;39721 -1;39626 -1;39731 -1;40212 -1;40288 -1;38621 -1;38682 -1;39617 -1;39722 -1;39627 -1;39732 -1;40213 -1;40289 -1;40474 -1;40520 -1;40702 -1;40778 -1;40710 -1;40786 -1;40844 -1;40880 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09396 B11328.150;34756 B11328.226;34840 B11328.181;35223 B11328.205;35402 B11328.182;35230 B11328.217;35410 B11328.183;35968 B11328.206;36103 B11328.184;38620 B11328.224;38681 B11328.185;39616 B11328.207;39721 B11328.186;39626 B11328.218;39731 B11328.187;40212 B11328.208;40288 B11328.188;38621 B11328.227;38682 B11328.189;39617 B11328.209;39722 B11328.190;39627 B11328.219;39732 B11328.191;40213 B11328.210;40289 B11328.192;40474 B11328.225;40520 B11328.193;40702 B11328.211;40778 B11328.194;40710 B11328.220;40786 B11328.195;40844 B11328.212;40880 B11328.196"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1506875) 67108864, degreeTerms% "03713 1;03717 -1;09407 -1;11686 -2;11927 -1;14056 -1;15294 -2;15743 -1;14176 -1;15365 -2;15783 -1;15514 -1;15837 -2;15915 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03717 B11328.133;09407 B11328.150;11686 B11328.135;11686 B11328.151;11927 B11328.137;14056 B11328.152;15294 B11328.232;15294 B11328.242;15743 B11328.141;14176 B11328.154;15365 B11328.233;15365 B11328.249;15783 B11328.145;15514 B11328.156;15837 B11328.147;15837 B11328.234;15915 B11328.149"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-78255) 8388608, degreeTerms% "03713 1;03716 -1;09473 -1;11686 -1;11754 -1;11927 -1;14245 -1;15294 -1;15404 -1;15743 -1;14318 -1;15365 -1;15416 -1;15783 -1;15635 -1;15837 -1;15877 -1;15915 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03716 B11328.229;09473 B11328.134;11686 B11328.135;11754 B11328.136;11927 B11328.137;14245 B11328.138;15294 B11328.232;15404 B11328.250;15743 B11328.141;14318 B11328.142;15365 B11328.233;15416 B11328.144;15783 B11328.145;15635 B11328.146;15837 B11328.147;15877 B11328.251;15915 B11328.149"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-78255) 8388608, degreeTerms% "03713 1;03716 -1;09473 -1;11686 -1;11754 -1;11927 -1;14245 -1;15294 -1;15404 -1;15743 -1;14318 -1;15365 -1;15416 -1;15783 -1;15635 -1;15837 -1;15877 -1;15915 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-209937) 16777216, degreeTerms% "03713 1;03715 -1;12141 -1;14056 -1;14245 -2;15294 -2;15404 -1;15743 -1;14330 -1;15514 -1;15635 -2;15837 -2;15877 -1;15915 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03715 B11328.133;12141 B11328.163;14056 B11328.152;14245 B11328.138;15294 B11328.232;14245 B11328.159;15294 B11328.242;15404 B11328.250;15743 B11328.141;14330 B11328.164;15514 B11328.156;15635 B11328.146;15837 B11328.147;15635 B11328.161;15837 B11328.234;15877 B11328.251;15915 B11328.149"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03713 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-824493) 67108864, degreeTerms% "03713 1;03714 -1;12227 -1;14176 -1;14318 -2;15365 -2;15416 -1;15783 -1;14330 -1;15514 -1;15635 -2;15837 -2;15877 -1;15915 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03714 B11328.133;12227 B11328.235;14176 B11328.154;14318 B11328.142;15365 B11328.233;14318 B11328.160;15365 B11328.249;15416 B11328.144;15783 B11328.145;14330 B11328.164;15514 B11328.156;15635 B11328.146;15837 B11328.147;15635 B11328.161;15837 B11328.234;15877 B11328.251;15915 B11328.149"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1506681) 33554432, degreeTerms% "09402 1;09407 -1;17902 -1;19861 -2;21075 -1;23118 -1;27247 -2;31257 -1;23138 -1;27259 -2;31266 -1;30710 -1;36989 -2;38114 -1;34848 -1;35428 -2;36118 -1;38683 -1;39735 -2;40290 -1;38691 -1;39746 -2;40299 -1;40521 -1;40788 -2;40881 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09407 B11328.150;17902 B11328.165;19861 B11328.166;19861 B11328.167;21075 B11328.168;23118 B11328.169;27247 B11328.236;27247 B11328.252;31257 B11328.172;23138 B11328.173;27259 B11328.237;27259 B11328.253;31266 B11328.176;30710 B11328.177;36989 B11328.178;36989 B11328.238;38114 B11328.180;34848 B11328.181;35428 B11328.182;35428 B11328.183;36118 B11328.184;38683 B11328.185;39735 B11328.186;39735 B11328.187;40290 B11328.188;38691 B11328.189;39746 B11328.190;39746 B11328.191;40299 B11328.192;40521 B11328.193;40788 B11328.194;40788 B11328.195;40881 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-356029) 33554432, degreeTerms% "09402 1;09406 -1;19367 -1;19861 -1;21004 -1;21075 -1;26917 -1;27247 -1;31108 -1;31257 -1;26938 -1;27259 -1;31116 -1;31266 -1;36918 -1;36989 -1;38075 -1;38114 -1;35239 -1;35428 -1;35976 -1;36118 -1;39630 -1;39735 -1;40214 -1;40290 -1;39641 -1;39746 -1;40223 -1;40299 -1;40712 -1;40788 -1;40845 -1;40881 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09406 B11328.231;19367 B11328.197;19861 B11328.166;21004 B11328.198;21075 B11328.168;26917 B11328.199;27247 B11328.236;31108 B11328.200;31257 B11328.172;26938 B11328.201;27259 B11328.237;31116 B11328.202;31266 B11328.176;36918 B11328.203;36989 B11328.178;38075 B11328.204;38114 B11328.180;35239 B11328.205;35428 B11328.182;35976 B11328.206;36118 B11328.184;39630 B11328.207;39735 B11328.186;40214 B11328.208;40290 B11328.188;39641 B11328.209;39746 B11328.190;40223 B11328.210;40299 B11328.192;40712 B11328.211;40788 B11328.194;40845 B11328.212;40881 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-356029) 33554432, degreeTerms% "09402 1;09406 -1;19367 -1;19861 -1;21004 -1;21075 -1;26917 -1;27247 -1;31108 -1;31257 -1;26938 -1;27259 -1;31116 -1;31266 -1;36918 -1;36989 -1;38075 -1;38114 -1;35239 -1;35428 -1;35976 -1;36118 -1;39630 -1;39735 -1;40214 -1;40290 -1;39641 -1;39746 -1;40223 -1;40299 -1;40712 -1;40788 -1;40845 -1;40881 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-298803) 16777216, degreeTerms% "09402 1;09405 -1;22612 -1;23118 -1;26917 -2;27247 -2;31108 -1;31257 -1;30366 -1;30710 -1;36918 -2;36989 -2;38075 -1;38114 -1;38622 -1;38683 -1;39630 -2;39735 -2;40214 -1;40290 -1;40475 -1;40521 -1;40712 -2;40788 -2;40845 -1;40881 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09405 B11328.150;22612 B11328.222;23118 B11328.169;26917 B11328.199;27247 B11328.236;26917 B11328.214;27247 B11328.252;31108 B11328.200;31257 B11328.172;30366 B11328.223;30710 B11328.177;36918 B11328.203;36989 B11328.178;36918 B11328.216;36989 B11328.238;38075 B11328.204;38114 B11328.180;38622 B11328.224;38683 B11328.185;39630 B11328.207;39735 B11328.186;39630 B11328.218;39735 B11328.187;40214 B11328.208;40290 B11328.188;40475 B11328.225;40521 B11328.193;40712 B11328.211;40788 B11328.194;40712 B11328.220;40788 B11328.195;40845 B11328.212;40881 B11328.196"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1826067) 67108864, degreeTerms% "09402 1;09404 -1;22630 -1;23138 -1;26938 -2;27259 -2;31116 -1;31266 -1;30366 -1;30710 -1;36918 -2;36989 -2;38075 -1;38114 -1;38630 -1;38691 -1;39641 -2;39746 -2;40223 -1;40299 -1;40475 -1;40521 -1;40712 -2;40788 -2;40845 -1;40881 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09404 B11328.150;22630 B11328.239;23138 B11328.173;26938 B11328.201;27259 B11328.237;26938 B11328.215;27259 B11328.253;31116 B11328.202;31266 B11328.176;30366 B11328.223;30710 B11328.177;36918 B11328.203;36989 B11328.178;36918 B11328.216;36989 B11328.238;38075 B11328.204;38114 B11328.180;38630 B11328.227;38691 B11328.189;39641 B11328.209;39746 B11328.190;39641 B11328.219;39746 B11328.191;40223 B11328.210;40299 B11328.192;40475 B11328.225;40521 B11328.193;40712 B11328.211;40788 B11328.194;40712 B11328.220;40788 B11328.195;40845 B11328.212;40881 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09402 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1018207) 33554432, degreeTerms% "09402 1;09403 -1;34763 -1;34848 -1;35239 -2;35428 -2;35976 -1;36118 -1;38622 -1;38683 -1;39630 -2;39735 -2;40214 -1;40290 -1;38630 -1;38691 -1;39641 -2;39746 -2;40223 -1;40299 -1;40475 -1;40521 -1;40712 -2;40788 -2;40845 -1;40881 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09403 B11328.150;34763 B11328.226;34848 B11328.181;35239 B11328.205;35428 B11328.182;35239 B11328.217;35428 B11328.183;35976 B11328.206;36118 B11328.184;38622 B11328.224;38683 B11328.185;39630 B11328.207;39735 B11328.186;39630 B11328.218;39735 B11328.187;40214 B11328.208;40290 B11328.188;38630 B11328.227;38691 B11328.189;39641 B11328.209;39746 B11328.190;39641 B11328.219;39746 B11328.191;40223 B11328.210;40299 B11328.192;40475 B11328.225;40521 B11328.193;40712 B11328.211;40788 B11328.194;40712 B11328.220;40788 B11328.195;40845 B11328.212;40881 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-149035) 8388608, degreeTerms% "03726 1;03729 -1;09412 -1;11692 -2;11932 -1;14069 -2;15306 -4;15754 -2;15519 -1;15842 -2;15919 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03729 B11328.133;09412 B11328.150;11692 B11328.135;11692 B11328.151;11932 B11328.137;14069 B11328.152;15306 B11328.232;15306 B11328.242;15754 B11328.141;14069 B11328.154;15306 B11328.233;15306 B11328.249;15754 B11328.145;15519 B11328.156;15842 B11328.147;15842 B11328.234;15919 B11328.149"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-389907) 33554432, degreeTerms% "03726 1;03728 -1;09479 -1;11692 -1;11759 -1;11932 -1;14272 -2;15306 -2;15410 -2;15754 -2;15655 -1;15842 -1;15882 -1;15919 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03728 B11328.229;09479 B11328.134;11692 B11328.135;11759 B11328.136;11932 B11328.137;14272 B11328.138;15306 B11328.232;15410 B11328.140;15754 B11328.141;14272 B11328.142;15306 B11328.233;15410 B11328.144;15754 B11328.145;15655 B11328.146;15842 B11328.147;15882 B11328.148;15919 B11328.149"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-389907) 33554432, degreeTerms% "03726 1;03728 -1;09479 -1;11692 -1;11759 -1;11932 -1;14272 -2;15306 -2;15410 -2;15754 -2;15655 -1;15842 -1;15882 -1;15919 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03726 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-282205) 33554432, degreeTerms% "03726 1;03727 -1;12166 -1;14069 -1;14272 -2;15306 -2;15410 -1;15754 -1;14348 -1;15519 -1;15655 -2;15842 -2;15882 -1;15919 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03727 B11328.162;12166 B11328.163;14069 B11328.152;14272 B11328.138;15306 B11328.232;14272 B11328.159;15306 B11328.242;15410 B11328.140;15754 B11328.141;14348 B11328.164;15519 B11328.156;15655 B11328.146;15842 B11328.147;15655 B11328.161;15842 B11328.234;15882 B11328.148;15919 B11328.149"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-282205) 33554432, degreeTerms% "03726 1;03727 -1;12166 -1;14069 -1;14272 -2;15306 -2;15410 -1;15754 -1;14348 -1;15519 -1;15655 -2;15842 -2;15882 -1;15919 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (61189) 16777216, degreeTerms% "09408 1;09412 -1;17903 -1;19862 -2;21076 -1;23120 -2;27249 -4;31259 -2;30711 -1;36990 -2;38115 -1;34849 -1;35429 -2;36119 -1;38684 -2;39736 -4;40291 -2;40522 -1;40789 -2;40882 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09412 B11328.150;17903 B11328.165;19862 B11328.166;19862 B11328.167;21076 B11328.168;23120 B11328.169;27249 B11328.236;27249 B11328.252;31259 B11328.172;23120 B11328.173;27249 B11328.237;27249 B11328.253;31259 B11328.176;30711 B11328.177;36990 B11328.178;36990 B11328.238;38115 B11328.180;34849 B11328.181;35429 B11328.182;35429 B11328.183;36119 B11328.184;38684 B11328.185;39736 B11328.186;39736 B11328.187;40291 B11328.188;38684 B11328.189;39736 B11328.190;39736 B11328.191;40291 B11328.192;40522 B11328.193;40789 B11328.194;40789 B11328.195;40882 B11328.196"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-806831) 67108864, degreeTerms% "09408 1;09411 -1;19368 -1;19862 -1;21005 -1;21076 -1;26919 -2;27249 -2;31109 -2;31259 -2;36919 -1;36990 -1;38076 -1;38115 -1;35240 -1;35429 -1;35977 -1;36119 -1;39631 -2;39736 -2;40215 -2;40291 -2;40713 -1;40789 -1;40846 -1;40882 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09411 B11328.231;19368 B11328.197;19862 B11328.166;21005 B11328.198;21076 B11328.168;26919 B11328.199;27249 B11328.236;31109 B11328.200;31259 B11328.172;26919 B11328.201;27249 B11328.237;31109 B11328.202;31259 B11328.176;36919 B11328.203;36990 B11328.178;38076 B11328.204;38115 B11328.180;35240 B11328.205;35429 B11328.182;35977 B11328.206;36119 B11328.184;39631 B11328.207;39736 B11328.186;40215 B11328.208;40291 B11328.188;39631 B11328.209;39736 B11328.190;40215 B11328.210;40291 B11328.192;40713 B11328.211;40789 B11328.194;40846 B11328.212;40882 B11328.196"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-806831) 67108864, degreeTerms% "09408 1;09411 -1;19368 -1;19862 -1;21005 -1;21076 -1;26919 -2;27249 -2;31109 -2;31259 -2;36919 -1;36990 -1;38076 -1;38115 -1;35240 -1;35429 -1;35977 -1;36119 -1;39631 -2;39736 -2;40215 -2;40291 -2;40713 -1;40789 -1;40846 -1;40882 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1195229) 67108864, degreeTerms% "09408 1;09410 -1;22614 -1;23120 -1;26919 -2;27249 -2;31109 -1;31259 -1;30367 -1;30711 -1;36919 -2;36990 -2;38076 -1;38115 -1;38623 -1;38684 -1;39631 -2;39736 -2;40215 -1;40291 -1;40476 -1;40522 -1;40713 -2;40789 -2;40846 -1;40882 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09410 B11328.221;22614 B11328.222;23120 B11328.169;26919 B11328.199;27249 B11328.236;26919 B11328.214;27249 B11328.252;31109 B11328.200;31259 B11328.172;30367 B11328.223;30711 B11328.177;36919 B11328.203;36990 B11328.178;36919 B11328.216;36990 B11328.238;38076 B11328.204;38115 B11328.180;38623 B11328.224;38684 B11328.185;39631 B11328.207;39736 B11328.186;39631 B11328.218;39736 B11328.187;40215 B11328.208;40291 B11328.188;40476 B11328.225;40522 B11328.193;40713 B11328.211;40789 B11328.194;40713 B11328.220;40789 B11328.195;40846 B11328.212;40882 B11328.196"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1195229) 67108864, degreeTerms% "09408 1;09410 -1;22614 -1;23120 -1;26919 -2;27249 -2;31109 -1;31259 -1;30367 -1;30711 -1;36919 -2;36990 -2;38076 -1;38115 -1;38623 -1;38684 -1;39631 -2;39736 -2;40215 -1;40291 -1;40476 -1;40522 -1;40713 -2;40789 -2;40846 -1;40882 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09408 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-692991) 33554432, degreeTerms% "09408 1;09409 -1;34764 -1;34849 -1;35240 -2;35429 -2;35977 -1;36119 -1;38623 -2;38684 -2;39631 -4;39736 -4;40215 -2;40291 -2;40476 -1;40522 -1;40713 -2;40789 -2;40846 -1;40882 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09409 B11328.150;34764 B11328.226;34849 B11328.181;35240 B11328.205;35429 B11328.182;35240 B11328.217;35429 B11328.183;35977 B11328.206;36119 B11328.184;38623 B11328.224;38684 B11328.185;39631 B11328.207;39736 B11328.186;39631 B11328.218;39736 B11328.187;40215 B11328.208;40291 B11328.188;38623 B11328.227;38684 B11328.189;39631 B11328.209;39736 B11328.190;39631 B11328.219;39736 B11328.191;40215 B11328.210;40291 B11328.192;40476 B11328.225;40522 B11328.193;40713 B11328.211;40789 B11328.194;40713 B11328.220;40789 B11328.195;40846 B11328.212;40882 B11328.196"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (409761) 67108864, degreeTerms% "09413 1;09418 -1;17904 -1;19864 -2;21077 -1;23122 -1;27251 -2;31260 -1;23140 -1;27261 -2;31267 -1;30714 -1;36992 -2;38116 -1;34844 -1;35422 -2;36113 -1;38685 -1;39737 -2;40292 -1;38692 -1;39747 -2;40300 -1;40523 -1;40790 -2;40883 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09418 B11328.150;17904 B11328.165;19864 B11328.166;19864 B11328.167;21077 B11328.168;23122 B11328.169;27251 B11328.236;27251 B11328.252;31260 B11328.172;23140 B11328.173;27261 B11328.237;27261 B11328.253;31267 B11328.176;30714 B11328.177;36992 B11328.178;36992 B11328.238;38116 B11328.180;34844 B11328.181;35422 B11328.182;35422 B11328.183;36113 B11328.184;38685 B11328.185;39737 B11328.186;39737 B11328.187;40292 B11328.188;38692 B11328.189;39747 B11328.190;39747 B11328.191;40300 B11328.192;40523 B11328.193;40790 B11328.194;40790 B11328.195;40883 B11328.196"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (382639) 67108864, degreeTerms% "09413 1;09417 -1;19369 -1;19864 -1;21006 -1;21077 -1;26920 -1;27251 -1;31110 -1;31260 -1;26939 -1;27261 -1;31117 -1;31267 -1;36921 -1;36992 -1;38077 -1;38116 -1;35234 -1;35422 -1;35971 -1;36113 -1;39632 -1;39737 -1;40216 -1;40292 -1;39642 -1;39747 -1;40224 -1;40300 -1;40714 -1;40790 -1;40847 -1;40883 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09417 B11328.231;19369 B11328.197;19864 B11328.166;21006 B11328.198;21077 B11328.168;26920 B11328.199;27251 B11328.236;31110 B11328.200;31260 B11328.172;26939 B11328.201;27261 B11328.237;31117 B11328.202;31267 B11328.176;36921 B11328.203;36992 B11328.178;38077 B11328.204;38116 B11328.180;35234 B11328.205;35422 B11328.182;35971 B11328.206;36113 B11328.184;39632 B11328.207;39737 B11328.186;40216 B11328.208;40292 B11328.188;39642 B11328.209;39747 B11328.190;40224 B11328.210;40300 B11328.192;40714 B11328.211;40790 B11328.194;40847 B11328.212;40883 B11328.196"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (382639) 67108864, degreeTerms% "09413 1;09417 -1;19369 -1;19864 -1;21006 -1;21077 -1;26920 -1;27251 -1;31110 -1;31260 -1;26939 -1;27261 -1;31117 -1;31267 -1;36921 -1;36992 -1;38077 -1;38116 -1;35234 -1;35422 -1;35971 -1;36113 -1;39632 -1;39737 -1;40216 -1;40292 -1;39642 -1;39747 -1;40224 -1;40300 -1;40714 -1;40790 -1;40847 -1;40883 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1234155) 67108864, degreeTerms% "09413 1;09416 -1;22615 -1;23122 -1;26920 -2;27251 -2;31110 -1;31260 -1;30369 -1;30714 -1;36921 -2;36992 -2;38077 -1;38116 -1;38624 -1;38685 -1;39632 -2;39737 -2;40216 -1;40292 -1;40477 -1;40523 -1;40714 -2;40790 -2;40847 -1;40883 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09416 B11328.150;22615 B11328.222;23122 B11328.169;26920 B11328.199;27251 B11328.236;26920 B11328.214;27251 B11328.252;31110 B11328.200;31260 B11328.172;30369 B11328.223;30714 B11328.177;36921 B11328.203;36992 B11328.178;36921 B11328.216;36992 B11328.238;38077 B11328.204;38116 B11328.180;38624 B11328.224;38685 B11328.185;39632 B11328.207;39737 B11328.186;39632 B11328.218;39737 B11328.187;40216 B11328.208;40292 B11328.188;40477 B11328.225;40523 B11328.193;40714 B11328.211;40790 B11328.194;40714 B11328.220;40790 B11328.195;40847 B11328.212;40883 B11328.196"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-79337) 4194304, degreeTerms% "09413 1;09415 -1;22631 -1;23140 -1;26939 -2;27261 -2;31117 -1;31267 -1;30369 -1;30714 -1;36921 -2;36992 -2;38077 -1;38116 -1;38631 -1;38692 -1;39642 -2;39747 -2;40224 -1;40300 -1;40477 -1;40523 -1;40714 -2;40790 -2;40847 -1;40883 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09415 B11328.150;22631 B11328.239;23140 B11328.173;26939 B11328.201;27261 B11328.237;26939 B11328.215;27261 B11328.253;31117 B11328.202;31267 B11328.176;30369 B11328.223;30714 B11328.177;36921 B11328.203;36992 B11328.178;36921 B11328.216;36992 B11328.238;38077 B11328.204;38116 B11328.180;38631 B11328.227;38692 B11328.189;39642 B11328.209;39747 B11328.190;39642 B11328.219;39747 B11328.191;40224 B11328.210;40300 B11328.192;40477 B11328.225;40523 B11328.193;40714 B11328.211;40790 B11328.194;40714 B11328.220;40790 B11328.195;40847 B11328.212;40883 B11328.196"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09413 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-295205) 33554432, degreeTerms% "09413 1;09414 -1;34759 -1;34844 -1;35234 -2;35422 -2;35971 -1;36113 -1;38624 -1;38685 -1;39632 -2;39737 -2;40216 -1;40292 -1;38631 -1;38692 -1;39642 -2;39747 -2;40224 -1;40300 -1;40477 -1;40523 -1;40714 -2;40790 -2;40847 -1;40883 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09414 B11328.150;34759 B11328.226;34844 B11328.181;35234 B11328.205;35422 B11328.182;35234 B11328.217;35422 B11328.183;35971 B11328.206;36113 B11328.184;38624 B11328.224;38685 B11328.185;39632 B11328.207;39737 B11328.186;39632 B11328.218;39737 B11328.187;40216 B11328.208;40292 B11328.188;38631 B11328.227;38692 B11328.189;39642 B11328.209;39747 B11328.190;39642 B11328.219;39747 B11328.191;40224 B11328.210;40300 B11328.192;40477 B11328.225;40523 B11328.193;40714 B11328.211;40790 B11328.194;40714 B11328.220;40790 B11328.195;40847 B11328.212;40883 B11328.196"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-213949) 8388608, degreeTerms% "03692 1;03695 -1;09424 -1;11665 -2;11921 -1;14094 -1;15323 -2;15726 -1;14201 -1;15336 -2;15731 -1;15564 -1;15860 -2;15909 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03695 B11328.133;09424 B11328.158;11665 B11328.151;11665 B11328.136;11921 B11328.137;14094 B11328.159;15323 B11328.153;15323 B11328.140;15726 B11328.141;14201 B11328.160;15336 B11328.155;15336 B11328.144;15731 B11328.145;15564 B11328.161;15860 B11328.157;15860 B11328.148;15909 B11328.149"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-205963) 33554432, degreeTerms% "03692 1;03699 -1;09399 -1;11665 -1;11634 -1;11921 -1;14139 -1;15323 -1;15280 -1;15726 -1;14167 -1;15336 -1;15286 -1;15731 -1;15591 -1;15860 -1;15830 -1;15909 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03699 B11328.254;09399 B11328.150;11634 B11328.135;11665 B11328.151;11921 B11328.137;14139 B11328.152;15280 B11328.232;15323 B11328.153;15726 B11328.141;14167 B11328.154;15286 B11328.143;15336 B11328.155;15731 B11328.145;15591 B11328.156;15830 B11328.147;15860 B11328.157;15909 B11328.149"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-205963) 33554432, degreeTerms% "03692 1;03699 -1;09399 -1;11665 -1;11634 -1;11921 -1;14139 -1;15323 -1;15280 -1;15726 -1;14167 -1;15336 -1;15286 -1;15731 -1;15591 -1;15860 -1;15830 -1;15909 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1774749) 33554432, degreeTerms% "03692 1;03694 -1;12172 -1;14094 -1;14139 -2;15323 -2;15280 -1;15726 -1;14371 -1;15564 -1;15591 -2;15860 -2;15830 -1;15909 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03694 B11328.133;12172 B11328.247;14139 B11328.152;14139 B11328.138;15280 B11328.232;14094 B11328.159;15323 B11328.153;15323 B11328.140;15726 B11328.141;14371 B11328.248;15591 B11328.156;15591 B11328.146;15830 B11328.147;15564 B11328.161;15860 B11328.157;15860 B11328.148;15909 B11328.149"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11504
end
