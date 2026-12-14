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
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14400
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P008
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P062
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-403179) 67108864, degreeTerms% "12245 1;12248 -1;23184 -1;23451 -1;30830 -3;31250 -3;37982 -3;38109 -3;43705 -1;43722 -1;44086 -1;44116 -1;44475 -3;44530 -3;44682 -3;44728 -3;44765 -1;44783 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12248 B14400.142;23184 B14400.187;23451 B14400.156;30830 B14400.188;31250 B14400.158;30830 B14400.189;31250 B14400.160;37982 B14400.190;38109 B14400.162;30830 B14400.191;31250 B14400.164;37982 B14400.192;38109 B14400.166;37982 B14400.193;38109 B14400.168;43705 B14400.194;43722 B14400.170;44086 B14400.221;44116 B14400.172;44475 B14400.196;44530 B14400.174;44475 B14400.197;44530 B14400.176;44682 B14400.198;44728 B14400.178;44475 B14400.199;44530 B14400.180;44682 B14400.200;44728 B14400.182;44682 B14400.201;44728 B14400.184;44765 B14400.202;44783 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;12247 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;38116 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;44728 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12247 B14400.203;23188 B14400.204;23458 B14400.157;30830 B14400.188;31250 B14400.158;30839 B14400.205;31260 B14400.161;37982 B14400.190;38109 B14400.162;30839 B14400.206;31260 B14400.165;37982 B14400.192;38109 B14400.166;37990 B14400.207;38116 B14400.169;43705 B14400.194;43722 B14400.170;44091 B14400.208;44123 B14400.173;44475 B14400.196;44530 B14400.174;44485 B14400.209;44540 B14400.177;44682 B14400.198;44728 B14400.178;44485 B14400.210;44540 B14400.181;44682 B14400.200;44728 B14400.182;44691 B14400.211;44737 B14400.185;44765 B14400.202;44783 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;12247 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;38116 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;44728 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def row3 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;12247 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;38116 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;44728 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-109659) 4194304, degreeTerms% "12245 1;12246 -1;43646 -1;43799 -1;44086 -1;44116 -1;44091 -3;44123 -3;44475 -3;44530 -3;44485 -3;44540 -3;44682 -3;44728 -3;44691 -1;44737 -1;44765 -1;44783 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12246 B14400.142;43646 B14400.212;43799 B14400.171;44086 B14400.221;44116 B14400.172;44091 B14400.208;44123 B14400.173;44475 B14400.196;44530 B14400.174;44091 B14400.213;44123 B14400.175;44475 B14400.197;44530 B14400.176;44485 B14400.209;44540 B14400.177;44682 B14400.198;44728 B14400.178;44091 B14400.214;44123 B14400.179;44475 B14400.199;44530 B14400.180;44485 B14400.210;44540 B14400.181;44682 B14400.200;44728 B14400.182;44485 B14400.215;44540 B14400.183;44682 B14400.201;44728 B14400.184;44691 B14400.211;44737 B14400.185;44765 B14400.202;44783 B14400.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-238419) 16777216, degreeTerms% "03771 1;03773 -1;12255 -1;14407 -1;14441 -1;15707 -1;14459 -2;15714 -2;15760 -2;15894 -2;15778 -1;15900 -1;15924 -1;15934 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03773 B14400.125;12255 B14400.151;14407 B14400.143;14441 B14400.128;15707 B14400.129;14459 B14400.152;15714 B14400.145;15760 B14400.132;15894 B14400.133;14459 B14400.153;15714 B14400.147;15760 B14400.136;15894 B14400.137;15778 B14400.154;15900 B14400.149;15924 B14400.140;15934 B14400.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1098799) 67108864, degreeTerms% "03771 1;03777 -1;12243 -1;14407 -1;14406 -1;15707 -1;14428 -2;15714 -2;15712 -2;15894 -2;15746 -1;15900 -1;15898 -1;15934 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03777 B14400.125;12243 B14400.142;14406 B14400.127;14407 B14400.143;15707 B14400.129;14428 B14400.144;15712 B14400.131;15714 B14400.145;15894 B14400.133;14428 B14400.146;15712 B14400.135;15714 B14400.147;15894 B14400.137;15746 B14400.148;15898 B14400.139;15900 B14400.149;15934 B14400.141"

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-355569) 33554432, degreeTerms% "03771 1;03774 -1;12253 -1;14441 -1;14406 -1;15707 -1;14456 -2;15760 -2;15712 -2;15894 -2;15775 -1;15924 -1;15898 -1;15934 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03774 B14400.125;12253 B14400.126;14406 B14400.127;14441 B14400.128;15707 B14400.129;14456 B14400.130;15712 B14400.131;15760 B14400.132;15894 B14400.133;14456 B14400.134;15712 B14400.135;15760 B14400.136;15894 B14400.137;15775 B14400.138;15898 B14400.139;15924 B14400.140;15934 B14400.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-327687) 16777216, degreeTerms% "03771 1;03772 -1;12279 -1;14459 -1;14428 -1;15714 -1;14456 -1;15760 -1;15712 -1;15894 -1;14488 -1;15778 -1;15746 -1;15900 -1;15775 -1;15924 -1;15898 -1;15934 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03772 B14400.217;12279 B14400.218;14428 B14400.144;14456 B14400.130;15712 B14400.131;14459 B14400.152;15714 B14400.145;15760 B14400.132;15894 B14400.133;14488 B14400.219;15746 B14400.148;15775 B14400.138;15898 B14400.139;15778 B14400.154;15900 B14400.149;15924 B14400.140;15934 B14400.141"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-327687) 16777216, degreeTerms% "03771 1;03772 -1;12279 -1;14459 -1;14428 -1;15714 -1;14456 -1;15760 -1;15712 -1;15894 -1;14488 -1;15778 -1;15746 -1;15900 -1;15775 -1;15924 -1;15898 -1;15934 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-323235) 67108864, degreeTerms% "12250 1;12255 -1;21613 -1;23452 -1;23459 -1;31251 -1;23462 -2;31252 -2;31262 -2;38110 -2;31265 -1;38111 -1;38118 -1;43723 -1;43806 -1;44119 -1;44126 -1;44534 -1;44128 -2;44535 -2;44544 -2;44732 -2;44546 -1;44733 -1;44741 -1;44787 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12255 B14400.142;21613 B14400.155;23452 B14400.156;23459 B14400.157;31251 B14400.158;23462 B14400.159;31252 B14400.160;31262 B14400.161;38110 B14400.162;23462 B14400.163;31252 B14400.164;31262 B14400.165;38110 B14400.166;31265 B14400.167;38111 B14400.168;38118 B14400.169;43723 B14400.170;43806 B14400.171;44119 B14400.172;44126 B14400.173;44534 B14400.174;44128 B14400.175;44535 B14400.176;44544 B14400.177;44732 B14400.178;44128 B14400.179;44535 B14400.180;44544 B14400.181;44732 B14400.182;44546 B14400.183;44733 B14400.184;44741 B14400.185;44787 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (8787) 16777216, degreeTerms% "12250 1;12254 -1;23183 -1;23452 -1;30831 -1;31251 -1;30832 -2;31252 -2;37983 -2;38110 -2;37984 -1;38111 -1;43706 -1;43723 -1;44085 -1;44119 -1;44479 -1;44534 -1;44480 -2;44535 -2;44686 -2;44732 -2;44687 -1;44733 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12254 B14400.142;23183 B14400.225;23452 B14400.156;30831 B14400.188;31251 B14400.158;30832 B14400.189;31252 B14400.160;37983 B14400.190;38110 B14400.162;30832 B14400.191;31252 B14400.164;37983 B14400.192;38110 B14400.166;37984 B14400.193;38111 B14400.168;43706 B14400.194;43723 B14400.170;44085 B14400.195;44119 B14400.172;44479 B14400.196;44534 B14400.174;44480 B14400.197;44535 B14400.176;44686 B14400.198;44732 B14400.178;44480 B14400.199;44535 B14400.180;44686 B14400.200;44732 B14400.182;44687 B14400.201;44733 B14400.184;44769 B14400.202;44787 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-159861) 67108864, degreeTerms% "12250 1;12253 -1;23189 -1;23459 -1;30831 -1;31251 -1;30841 -2;31262 -2;37983 -2;38110 -2;37992 -1;38118 -1;43706 -1;43723 -1;44094 -1;44126 -1;44479 -1;44534 -1;44489 -2;44544 -2;44686 -2;44732 -2;44695 -1;44741 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12253 B14400.142;23189 B14400.204;23459 B14400.157;30831 B14400.188;31251 B14400.158;30841 B14400.205;31262 B14400.161;37983 B14400.190;38110 B14400.162;30841 B14400.206;31262 B14400.165;37983 B14400.192;38110 B14400.166;37992 B14400.207;38118 B14400.169;43706 B14400.194;43723 B14400.170;44094 B14400.226;44126 B14400.173;44479 B14400.196;44534 B14400.174;44489 B14400.209;44544 B14400.177;44686 B14400.198;44732 B14400.178;44489 B14400.210;44544 B14400.181;44686 B14400.200;44732 B14400.182;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-678673) 67108864, degreeTerms% "12250 1;12252 -1;23192 -1;23462 -1;30832 -1;31252 -1;30841 -1;31262 -1;37983 -1;38110 -1;30844 -1;31265 -1;37984 -1;38111 -1;37992 -1;38118 -1;43706 -1;43723 -1;44096 -1;44128 -1;44480 -1;44535 -1;44489 -1;44544 -1;44686 -1;44732 -1;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44741 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12252 B14400.222;23192 B14400.223;23462 B14400.159;30832 B14400.189;31252 B14400.160;30841 B14400.205;31262 B14400.161;37983 B14400.190;38110 B14400.162;30844 B14400.224;31265 B14400.167;37984 B14400.193;38111 B14400.168;37992 B14400.207;38118 B14400.169;43706 B14400.194;43723 B14400.170;44096 B14400.213;44128 B14400.175;44480 B14400.197;44535 B14400.176;44489 B14400.209;44544 B14400.177;44686 B14400.198;44732 B14400.178;44491 B14400.215;44546 B14400.183;44687 B14400.201;44733 B14400.184;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-678673) 67108864, degreeTerms% "12250 1;12252 -1;23192 -1;23462 -1;30832 -1;31252 -1;30841 -1;31262 -1;37983 -1;38110 -1;30844 -1;31265 -1;37984 -1;38111 -1;37992 -1;38118 -1;43706 -1;43723 -1;44096 -1;44128 -1;44480 -1;44535 -1;44489 -1;44544 -1;44686 -1;44732 -1;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44741 -1;44769 -1;44787 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-90855) 8388608, degreeTerms% "12250 1;12251 -1;43653 -1;43806 -1;44085 -1;44119 -1;44094 -1;44126 -1;44479 -1;44534 -1;44096 -2;44128 -2;44480 -2;44535 -2;44489 -2;44544 -2;44686 -2;44732 -2;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44741 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12251 B14400.142;43653 B14400.212;43806 B14400.171;44085 B14400.195;44119 B14400.172;44094 B14400.226;44126 B14400.173;44479 B14400.196;44534 B14400.174;44096 B14400.213;44128 B14400.175;44480 B14400.197;44535 B14400.176;44489 B14400.209;44544 B14400.177;44686 B14400.198;44732 B14400.178;44096 B14400.214;44128 B14400.179;44480 B14400.199;44535 B14400.180;44489 B14400.210;44544 B14400.181;44686 B14400.200;44732 B14400.182;44491 B14400.215;44546 B14400.183;44687 B14400.201;44733 B14400.184;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows14464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1384539) 33554432, degreeTerms% "03782 1;03784 -1;12261 -1;14418 -1;14446 -2;15727 -2;15726 -1;15904 -1;14465 -1;15737 -1;15765 -2;15910 -2;15909 -1;15938 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03784 B14400.125;12261 B14400.227;14446 B14400.144;14446 B14400.130;15726 B14400.131;14418 B14400.152;15727 B14400.228;15727 B14400.229;15904 B14400.133;14465 B14400.230;15765 B14400.148;15765 B14400.138;15909 B14400.139;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B14400.141"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2925541) 67108864, degreeTerms% "03782 1;03785 -1;12260 -1;14418 -1;14445 -2;15727 -2;15725 -1;15904 -1;14463 -1;15737 -1;15763 -2;15910 -2;15907 -1;15938 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03785 B14400.125;12260 B14400.233;14445 B14400.143;14445 B14400.128;15725 B14400.129;14418 B14400.152;15727 B14400.228;15727 B14400.229;15904 B14400.133;14463 B14400.234;15763 B14400.147;15763 B14400.136;15907 B14400.137;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B14400.141"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-130449) 8388608, degreeTerms% "03782 1;03786 -1;12259 -1;14446 -1;14445 -1;15727 -1;14417 -1;15726 -1;15725 -1;15904 -1;14462 -1;15765 -1;15763 -1;15910 -1;15735 -1;15909 -1;15907 -1;15938 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03786 B14400.235;12259 B14400.142;14417 B14400.127;14445 B14400.143;15725 B14400.129;14446 B14400.144;15726 B14400.131;15727 B14400.228;15904 B14400.133;14462 B14400.146;15735 B14400.135;15763 B14400.147;15907 B14400.137;15765 B14400.148;15909 B14400.139;15910 B14400.231;15938 B14400.141"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-130449) 8388608, degreeTerms% "03782 1;03786 -1;12259 -1;14446 -1;14445 -1;15727 -1;14417 -1;15726 -1;15725 -1;15904 -1;14462 -1;15765 -1;15763 -1;15910 -1;15735 -1;15909 -1;15907 -1;15938 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-396631) 67108864, degreeTerms% "03782 1;03783 -1;12284 -1;14465 -1;14463 -1;15737 -1;14462 -2;15765 -2;15763 -2;15910 -2;15735 -1;15909 -1;15907 -1;15938 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03783 B14400.125;12284 B14400.236;14462 B14400.146;14462 B14400.134;15735 B14400.135;14463 B14400.234;15763 B14400.147;15763 B14400.136;15907 B14400.137;14465 B14400.230;15765 B14400.148;15765 B14400.138;15909 B14400.139;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B14400.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2357) 67108864, degreeTerms% "12256 1;12261 -1;21614 -1;23454 -1;23460 -2;31254 -2;31261 -1;38112 -1;23463 -1;31256 -1;31263 -2;38113 -2;38117 -1;43724 -1;43807 -1;44120 -1;44127 -2;44536 -2;44543 -1;44734 -1;44129 -1;44537 -1;44545 -2;44735 -2;44740 -1;44788 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12261 B14400.142;21614 B14400.155;23454 B14400.156;23460 B14400.157;31254 B14400.158;23460 B14400.159;31254 B14400.160;31261 B14400.161;38112 B14400.162;23463 B14400.163;31256 B14400.164;31263 B14400.165;38113 B14400.166;31263 B14400.167;38113 B14400.168;38117 B14400.169;43724 B14400.170;43807 B14400.171;44120 B14400.172;44127 B14400.173;44536 B14400.174;44127 B14400.175;44536 B14400.176;44543 B14400.177;44734 B14400.178;44129 B14400.179;44537 B14400.180;44545 B14400.181;44735 B14400.182;44545 B14400.183;44735 B14400.184;44740 B14400.185;44788 B14400.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-338591) 67108864, degreeTerms% "12256 1;12260 -1;23185 -1;23454 -1;30834 -2;31254 -2;37986 -1;38112 -1;30836 -1;31256 -1;37987 -2;38113 -2;43708 -1;43724 -1;44088 -1;44120 -1;44481 -2;44536 -2;44688 -1;44734 -1;44482 -1;44537 -1;44689 -2;44735 -2;44770 -1;44788 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12260 B14400.142;23185 B14400.187;23454 B14400.156;30834 B14400.188;31254 B14400.158;30834 B14400.189;31254 B14400.160;37986 B14400.190;38112 B14400.162;30836 B14400.191;31256 B14400.164;37987 B14400.192;38113 B14400.166;37987 B14400.193;38113 B14400.168;43708 B14400.194;43724 B14400.170;44088 B14400.195;44120 B14400.172;44481 B14400.196;44536 B14400.174;44481 B14400.197;44536 B14400.176;44688 B14400.198;44734 B14400.178;44482 B14400.199;44537 B14400.180;44689 B14400.200;44735 B14400.182;44689 B14400.201;44735 B14400.184;44770 B14400.202;44788 B14400.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-25421) 33554432, degreeTerms% "12256 1;12259 -1;23190 -1;23460 -1;30834 -1;31254 -1;30840 -1;31261 -1;37986 -1;38112 -1;30842 -1;31263 -1;37987 -1;38113 -1;37991 -1;38117 -1;43708 -1;43724 -1;44095 -1;44127 -1;44481 -1;44536 -1;44488 -1;44543 -1;44688 -1;44734 -1;44490 -1;44545 -1;44689 -1;44735 -1;44694 -1;44740 -1;44770 -1;44788 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12259 B14400.237;23190 B14400.204;23460 B14400.157;30834 B14400.188;31254 B14400.158;30840 B14400.205;31261 B14400.161;37986 B14400.190;38112 B14400.162;30842 B14400.206;31263 B14400.165;37987 B14400.192;38113 B14400.166;37991 B14400.207;38117 B14400.169;43708 B14400.194;43724 B14400.170;44095 B14400.238;44127 B14400.173;44481 B14400.196;44536 B14400.174;44488 B14400.209;44543 B14400.177;44688 B14400.198;44734 B14400.178;44490 B14400.210;44545 B14400.181;44689 B14400.200;44735 B14400.182;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-25421) 33554432, degreeTerms% "12256 1;12259 -1;23190 -1;23460 -1;30834 -1;31254 -1;30840 -1;31261 -1;37986 -1;38112 -1;30842 -1;31263 -1;37987 -1;38113 -1;37991 -1;38117 -1;43708 -1;43724 -1;44095 -1;44127 -1;44481 -1;44536 -1;44488 -1;44543 -1;44688 -1;44734 -1;44490 -1;44545 -1;44689 -1;44735 -1;44694 -1;44740 -1;44770 -1;44788 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-856113) 67108864, degreeTerms% "12256 1;12258 -1;23193 -1;23463 -1;30836 -1;31256 -1;30842 -2;31263 -2;37987 -2;38113 -2;37991 -1;38117 -1;43708 -1;43724 -1;44097 -1;44129 -1;44482 -1;44537 -1;44490 -2;44545 -2;44689 -2;44735 -2;44694 -1;44740 -1;44770 -1;44788 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12258 B14400.142;23193 B14400.239;23463 B14400.163;30836 B14400.191;31256 B14400.164;30842 B14400.206;31263 B14400.165;37987 B14400.192;38113 B14400.166;30842 B14400.224;31263 B14400.167;37987 B14400.193;38113 B14400.168;37991 B14400.207;38117 B14400.169;43708 B14400.194;43724 B14400.170;44097 B14400.214;44129 B14400.179;44482 B14400.199;44537 B14400.180;44490 B14400.210;44545 B14400.181;44689 B14400.200;44735 B14400.182;44490 B14400.215;44545 B14400.183;44689 B14400.201;44735 B14400.184;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (59879) 8388608, degreeTerms% "12256 1;12257 -1;43654 -1;43807 -1;44088 -1;44120 -1;44095 -2;44127 -2;44481 -2;44536 -2;44488 -1;44543 -1;44688 -1;44734 -1;44097 -1;44129 -1;44482 -1;44537 -1;44490 -2;44545 -2;44689 -2;44735 -2;44694 -1;44740 -1;44770 -1;44788 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12257 B14400.142;43654 B14400.212;43807 B14400.171;44088 B14400.195;44120 B14400.172;44095 B14400.238;44127 B14400.173;44481 B14400.196;44536 B14400.174;44095 B14400.240;44127 B14400.175;44481 B14400.197;44536 B14400.176;44488 B14400.209;44543 B14400.177;44688 B14400.198;44734 B14400.178;44097 B14400.214;44129 B14400.179;44482 B14400.199;44537 B14400.180;44490 B14400.210;44545 B14400.181;44689 B14400.200;44735 B14400.182;44490 B14400.215;44545 B14400.183;44689 B14400.201;44735 B14400.184;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (19295) 1048576, degreeTerms% "12262 1;12265 -1;21615 -1;23469 -4;31272 -6;38120 -4;43725 -1;43798 -1;44130 -4;44547 -6;44742 -4;44789 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12265 B14400.142;21615 B14400.155;23469 B14400.156;23469 B14400.157;31272 B14400.158;23469 B14400.159;31272 B14400.160;31272 B14400.161;38120 B14400.162;23469 B14400.163;31272 B14400.164;31272 B14400.165;38120 B14400.166;31272 B14400.167;38120 B14400.168;38120 B14400.169;43725 B14400.170;43798 B14400.171;44130 B14400.172;44130 B14400.173;44547 B14400.174;44130 B14400.175;44547 B14400.176;44547 B14400.177;44742 B14400.178;44130 B14400.179;44547 B14400.180;44547 B14400.181;44742 B14400.182;44547 B14400.183;44742 B14400.184;44742 B14400.185;44789 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12264 B14400.241;23194 B14400.187;23469 B14400.156;30845 B14400.188;31272 B14400.158;30845 B14400.189;31272 B14400.160;37994 B14400.190;38120 B14400.162;30845 B14400.191;31272 B14400.164;37994 B14400.192;38120 B14400.166;37994 B14400.193;38120 B14400.168;43710 B14400.194;43725 B14400.170;44098 B14400.221;44130 B14400.172;44492 B14400.196;44547 B14400.174;44492 B14400.197;44547 B14400.176;44696 B14400.198;44742 B14400.178;44492 B14400.199;44547 B14400.180;44696 B14400.200;44742 B14400.182;44696 B14400.201;44742 B14400.184;44771 B14400.202;44789 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows14480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2124241) 67108864, degreeTerms% "12262 1;12263 -1;43644 -1;43798 -1;44098 -4;44130 -4;44492 -6;44547 -6;44696 -4;44742 -4;44771 -1;44789 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12263 B14400.142;43644 B14400.212;43798 B14400.171;44098 B14400.221;44130 B14400.172;44098 B14400.208;44130 B14400.173;44492 B14400.196;44547 B14400.174;44098 B14400.213;44130 B14400.175;44492 B14400.197;44547 B14400.176;44492 B14400.209;44547 B14400.177;44696 B14400.198;44742 B14400.178;44098 B14400.214;44130 B14400.179;44492 B14400.199;44547 B14400.180;44492 B14400.210;44547 B14400.181;44696 B14400.200;44742 B14400.182;44492 B14400.215;44547 B14400.183;44696 B14400.201;44742 B14400.184;44696 B14400.211;44742 B14400.185;44771 B14400.202;44789 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-484733) 67108864, degreeTerms% "12266 1;12270 -1;21617 -1;23470 -2;31273 -1;23472 -2;31274 -4;38121 -2;31276 -1;38122 -2;43726 -1;43802 -1;44133 -2;44550 -1;44134 -2;44551 -4;44745 -2;44552 -1;44746 -2;44791 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12270 B14400.142;21617 B14400.155;23470 B14400.156;23470 B14400.157;31273 B14400.158;23472 B14400.159;31274 B14400.160;31274 B14400.161;38121 B14400.162;23472 B14400.163;31274 B14400.164;31274 B14400.165;38121 B14400.166;31276 B14400.167;38122 B14400.168;38122 B14400.169;43726 B14400.170;43802 B14400.171;44133 B14400.172;44133 B14400.173;44550 B14400.174;44134 B14400.175;44551 B14400.176;44551 B14400.177;44745 B14400.178;44134 B14400.179;44551 B14400.180;44551 B14400.181;44745 B14400.182;44552 B14400.183;44746 B14400.184;44746 B14400.185;44791 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-111717) 33554432, degreeTerms% "12266 1;12269 -1;23191 -1;23470 -1;30846 -1;31273 -1;30847 -2;31274 -2;37995 -2;38121 -2;37996 -1;38122 -1;43711 -1;43726 -1;44092 -1;44133 -1;44495 -1;44550 -1;44496 -2;44551 -2;44699 -2;44745 -2;44700 -1;44746 -1;44773 -1;44791 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12269 B14400.220;23191 B14400.225;23470 B14400.156;30846 B14400.188;31273 B14400.158;30847 B14400.189;31274 B14400.160;37995 B14400.190;38121 B14400.162;30847 B14400.191;31274 B14400.164;37995 B14400.192;38121 B14400.166;37996 B14400.193;38122 B14400.168;43711 B14400.194;43726 B14400.170;44092 B14400.195;44133 B14400.172;44495 B14400.196;44550 B14400.174;44496 B14400.197;44551 B14400.176;44699 B14400.198;44745 B14400.178;44496 B14400.199;44551 B14400.180;44699 B14400.200;44745 B14400.182;44700 B14400.201;44746 B14400.184;44773 B14400.202;44791 B14400.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-111717) 33554432, degreeTerms% "12266 1;12269 -1;23191 -1;23470 -1;30846 -1;31273 -1;30847 -2;31274 -2;37995 -2;38121 -2;37996 -1;38122 -1;43711 -1;43726 -1;44092 -1;44133 -1;44495 -1;44550 -1;44496 -2;44551 -2;44699 -2;44745 -2;44700 -1;44746 -1;44773 -1;44791 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (118377) 33554432, degreeTerms% "12266 1;12268 -1;23196 -1;23472 -1;30847 -2;31274 -2;37995 -1;38121 -1;30849 -1;31276 -1;37996 -2;38122 -2;43711 -1;43726 -1;44101 -1;44134 -1;44496 -2;44551 -2;44699 -1;44745 -1;44497 -1;44552 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12268 B14400.222;23196 B14400.223;23472 B14400.159;30847 B14400.189;31274 B14400.160;30847 B14400.205;31274 B14400.161;37995 B14400.190;38121 B14400.162;30849 B14400.224;31276 B14400.167;37996 B14400.193;38122 B14400.168;37996 B14400.207;38122 B14400.169;43711 B14400.194;43726 B14400.170;44101 B14400.213;44134 B14400.175;44496 B14400.197;44551 B14400.176;44496 B14400.209;44551 B14400.177;44699 B14400.198;44745 B14400.178;44497 B14400.215;44552 B14400.183;44700 B14400.201;44746 B14400.184;44700 B14400.211;44746 B14400.185;44773 B14400.202;44791 B14400.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (118377) 33554432, degreeTerms% "12266 1;12268 -1;23196 -1;23472 -1;30847 -2;31274 -2;37995 -1;38121 -1;30849 -1;31276 -1;37996 -2;38122 -2;43711 -1;43726 -1;44101 -1;44134 -1;44496 -2;44551 -2;44699 -1;44745 -1;44497 -1;44552 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (99365) 16777216, degreeTerms% "12266 1;12267 -1;43647 -1;43802 -1;44092 -2;44133 -2;44495 -1;44550 -1;44101 -2;44134 -2;44496 -4;44551 -4;44699 -2;44745 -2;44497 -1;44552 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12267 B14400.142;43647 B14400.212;43802 B14400.171;44092 B14400.195;44133 B14400.172;44092 B14400.226;44133 B14400.173;44495 B14400.196;44550 B14400.174;44101 B14400.213;44134 B14400.175;44496 B14400.197;44551 B14400.176;44496 B14400.209;44551 B14400.177;44699 B14400.198;44745 B14400.178;44101 B14400.214;44134 B14400.179;44496 B14400.199;44551 B14400.180;44496 B14400.210;44551 B14400.181;44699 B14400.200;44745 B14400.182;44497 B14400.215;44552 B14400.183;44700 B14400.201;44746 B14400.184;44700 B14400.211;44746 B14400.185;44773 B14400.202;44791 B14400.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7654715) 67108864, degreeTerms% "03760 1;03761 -1;12275 -1;14423 -2;15702 -1;14485 -2;15742 -4;15889 -2;15797 -1;15914 -2;15930 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03761 B14400.125;12275 B14400.236;14423 B14400.146;14423 B14400.134;15702 B14400.135;14485 B14400.153;15742 B14400.147;15742 B14400.136;15889 B14400.137;14485 B14400.219;15742 B14400.148;15742 B14400.138;15889 B14400.139;15797 B14400.154;15914 B14400.149;15914 B14400.140;15930 B14400.242"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1159419) 67108864, degreeTerms% "03760 1;03764 -1;12237 -1;14423 -1;14401 -1;15702 -1;14421 -2;15742 -2;15701 -2;15889 -2;15740 -1;15914 -1;15888 -1;15930 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03764 B14400.235;12237 B14400.142;14401 B14400.127;14421 B14400.143;15701 B14400.129;14421 B14400.144;15701 B14400.131;15740 B14400.145;15888 B14400.243;14423 B14400.146;15702 B14400.135;15742 B14400.147;15889 B14400.137;15742 B14400.148;15889 B14400.139;15914 B14400.149;15930 B14400.242"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-1159419) 67108864, degreeTerms% "03760 1;03764 -1;12237 -1;14423 -1;14401 -1;15702 -1;14421 -2;15742 -2;15701 -2;15889 -2;15740 -1;15914 -1;15888 -1;15930 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-916055) 67108864, degreeTerms% "03760 1;03762 -1;12273 -1;14485 -1;14421 -2;15742 -2;15701 -1;15889 -1;14483 -1;15797 -1;15740 -2;15914 -2;15888 -1;15930 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03762 B14400.244;12273 B14400.151;14421 B14400.143;14421 B14400.128;15701 B14400.129;14483 B14400.152;15740 B14400.145;15740 B14400.132;15888 B14400.243;14485 B14400.153;15742 B14400.147;15742 B14400.136;15889 B14400.137;15797 B14400.154;15914 B14400.149;15914 B14400.140;15930 B14400.242"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-916055) 67108864, degreeTerms% "03760 1;03762 -1;12273 -1;14485 -1;14421 -2;15742 -2;15701 -1;15889 -1;14483 -1;15797 -1;15740 -2;15914 -2;15888 -1;15930 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1468431) 16777216, degreeTerms% "12271 1;12275 -1;21618 -1;23473 -2;31277 -1;23480 -2;31281 -4;38123 -2;31291 -1;38127 -2;43727 -1;43810 -1;44142 -2;44564 -1;44146 -2;44567 -4;44757 -2;44572 -1;44761 -2;44792 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12275 B14400.142;21618 B14400.155;23473 B14400.156;23473 B14400.157;31277 B14400.158;23480 B14400.159;31281 B14400.160;31281 B14400.161;38123 B14400.162;23480 B14400.163;31281 B14400.164;31281 B14400.165;38123 B14400.166;31291 B14400.167;38127 B14400.168;38127 B14400.169;43727 B14400.170;43810 B14400.171;44142 B14400.172;44142 B14400.173;44564 B14400.174;44146 B14400.175;44567 B14400.176;44567 B14400.177;44757 B14400.178;44146 B14400.179;44567 B14400.180;44567 B14400.181;44757 B14400.182;44572 B14400.183;44761 B14400.184;44761 B14400.185;44792 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (748105) 67108864, degreeTerms% "12271 1;12274 -1;23186 -1;23473 -1;30850 -1;31277 -1;30854 -2;31281 -2;37998 -2;38123 -2;38004 -1;38127 -1;43713 -1;43727 -1;44089 -1;44142 -1;44509 -1;44564 -1;44512 -2;44567 -2;44711 -2;44757 -2;44715 -1;44761 -1;44774 -1;44792 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12274 B14400.220;23186 B14400.225;23473 B14400.156;30850 B14400.188;31277 B14400.158;30854 B14400.189;31281 B14400.160;37998 B14400.190;38123 B14400.162;30854 B14400.191;31281 B14400.164;37998 B14400.192;38123 B14400.166;38004 B14400.193;38127 B14400.168;43713 B14400.194;43727 B14400.170;44089 B14400.195;44142 B14400.172;44509 B14400.196;44564 B14400.174;44512 B14400.197;44567 B14400.176;44711 B14400.198;44757 B14400.178;44512 B14400.199;44567 B14400.180;44711 B14400.200;44757 B14400.182;44715 B14400.201;44761 B14400.184;44774 B14400.202;44792 B14400.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (748105) 67108864, degreeTerms% "12271 1;12274 -1;23186 -1;23473 -1;30850 -1;31277 -1;30854 -2;31281 -2;37998 -2;38123 -2;38004 -1;38127 -1;43713 -1;43727 -1;44089 -1;44142 -1;44509 -1;44564 -1;44512 -2;44567 -2;44711 -2;44757 -2;44715 -1;44761 -1;44774 -1;44792 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (504179) 67108864, degreeTerms% "12271 1;12273 -1;23197 -1;23480 -1;30854 -2;31281 -2;37998 -1;38123 -1;30864 -1;31291 -1;38004 -2;38127 -2;43713 -1;43727 -1;44104 -1;44146 -1;44512 -2;44567 -2;44711 -1;44757 -1;44517 -1;44572 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12273 B14400.222;23197 B14400.223;23480 B14400.159;30854 B14400.189;31281 B14400.160;30854 B14400.205;31281 B14400.161;37998 B14400.190;38123 B14400.162;30864 B14400.224;31291 B14400.167;38004 B14400.193;38127 B14400.168;38004 B14400.207;38127 B14400.169;43713 B14400.194;43727 B14400.170;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44567 B14400.177;44711 B14400.198;44757 B14400.178;44517 B14400.215;44572 B14400.183;44715 B14400.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (504179) 67108864, degreeTerms% "12271 1;12273 -1;23197 -1;23480 -1;30854 -2;31281 -2;37998 -1;38123 -1;30864 -1;31291 -1;38004 -2;38127 -2;43713 -1;43727 -1;44104 -1;44146 -1;44512 -2;44567 -2;44711 -1;44757 -1;44517 -1;44572 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12273 B14400.222;23197 B14400.223;23480 B14400.159;30854 B14400.189;31281 B14400.160;30854 B14400.205;31281 B14400.161;37998 B14400.190;38123 B14400.162;30864 B14400.224;31291 B14400.167;38004 B14400.193;38127 B14400.168;38004 B14400.207;38127 B14400.169;43713 B14400.194;43727 B14400.170;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44567 B14400.177;44711 B14400.198;44757 B14400.178;44517 B14400.215;44572 B14400.183;44715 B14400.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-94011) 33554432, degreeTerms% "12271 1;12272 -1;43655 -1;43810 -1;44089 -2;44142 -2;44509 -1;44564 -1;44104 -2;44146 -2;44512 -4;44567 -4;44711 -2;44757 -2;44517 -1;44572 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12272 B14400.142;43655 B14400.212;43810 B14400.171;44089 B14400.195;44142 B14400.172;44089 B14400.226;44142 B14400.173;44509 B14400.196;44564 B14400.174;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44567 B14400.177;44711 B14400.198;44757 B14400.178;44104 B14400.246;44146 B14400.179;44512 B14400.199;44567 B14400.180;44512 B14400.210;44567 B14400.181;44711 B14400.200;44757 B14400.182;44517 B14400.215;44572 B14400.183;44715 B14400.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-823893) 67108864, degreeTerms% "03768 1;03769 -1;12281 -1;14429 -1;14458 -2;15713 -2;15759 -1;15893 -1;14490 -1;15747 -1;15777 -2;15899 -2;15923 -1;15933 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03769 B14400.125;12281 B14400.236;14429 B14400.146;14458 B14400.134;15713 B14400.135;14458 B14400.153;15713 B14400.147;15759 B14400.136;15893 B14400.137;14490 B14400.219;15747 B14400.148;15777 B14400.138;15899 B14400.139;15777 B14400.154;15899 B14400.149;15923 B14400.140;15933 B14400.242"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-115887) 16777216, degreeTerms% "03768 1;03776 -1;12242 -1;14429 -1;14405 -2;15713 -2;15706 -1;15893 -1;14427 -1;15747 -1;15711 -2;15899 -2;15892 -1;15933 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03776 B14400.125;12242 B14400.142;14405 B14400.127;14405 B14400.143;15706 B14400.129;14427 B14400.144;15711 B14400.131;15711 B14400.145;15892 B14400.243;14429 B14400.146;15713 B14400.135;15713 B14400.147;15893 B14400.137;15747 B14400.148;15899 B14400.139;15899 B14400.149;15933 B14400.242"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-54471) 8388608, degreeTerms% "03768 1;03772 -1;12252 -1;14458 -1;14405 -1;15713 -1;14439 -1;15759 -1;15706 -1;15893 -1;14455 -1;15777 -1;15711 -1;15899 -1;15757 -1;15923 -1;15892 -1;15933 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03772 B14400.216;12252 B14400.126;14405 B14400.127;14439 B14400.128;15706 B14400.129;14455 B14400.130;15711 B14400.131;15757 B14400.132;15892 B14400.243;14458 B14400.134;15713 B14400.135;15759 B14400.136;15893 B14400.137;15777 B14400.138;15899 B14400.139;15923 B14400.140;15933 B14400.242"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-54471) 8388608, degreeTerms% "03768 1;03772 -1;12252 -1;14458 -1;14405 -1;15713 -1;14439 -1;15759 -1;15706 -1;15893 -1;14455 -1;15777 -1;15711 -1;15899 -1;15757 -1;15923 -1;15892 -1;15933 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498619) 67108864, degreeTerms% "03768 1;03770 -1;12278 -1;14490 -1;14427 -1;15747 -1;14455 -2;15777 -2;15711 -2;15899 -2;15757 -1;15923 -1;15892 -1;15933 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03770 B14400.125;12278 B14400.218;14427 B14400.144;14455 B14400.130;15711 B14400.131;14455 B14400.152;15711 B14400.145;15757 B14400.132;15892 B14400.243;14490 B14400.219;15747 B14400.148;15777 B14400.138;15899 B14400.139;15777 B14400.154;15899 B14400.149;15923 B14400.140;15933 B14400.242"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1363881) 67108864, degreeTerms% "12276 1;12281 -1;21619 -1;23474 -1;23476 -2;31278 -2;31284 -1;38124 -1;23481 -1;31282 -1;31287 -2;38125 -2;38129 -1;43728 -1;43811 -1;44143 -1;44144 -2;44565 -2;44569 -1;44758 -1;44147 -1;44568 -1;44571 -2;44759 -2;44762 -1;44793 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12281 B14400.142;21619 B14400.155;23474 B14400.156;23476 B14400.157;31278 B14400.158;23476 B14400.159;31278 B14400.160;31284 B14400.161;38124 B14400.162;23481 B14400.163;31282 B14400.164;31287 B14400.165;38125 B14400.166;31287 B14400.167;38125 B14400.168;38129 B14400.169;43728 B14400.170;43811 B14400.171;44143 B14400.172;44144 B14400.173;44565 B14400.174;44144 B14400.175;44565 B14400.176;44569 B14400.177;44758 B14400.178;44147 B14400.179;44568 B14400.180;44571 B14400.181;44759 B14400.182;44571 B14400.183;44759 B14400.184;44762 B14400.185;44793 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1011757) 67108864, degreeTerms% "12276 1;12280 -1;23187 -1;23474 -1;30851 -2;31278 -2;37999 -1;38124 -1;30855 -1;31282 -1;38000 -2;38125 -2;43714 -1;43728 -1;44090 -1;44143 -1;44510 -2;44565 -2;44712 -1;44758 -1;44513 -1;44568 -1;44713 -2;44759 -2;44775 -1;44793 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12280 B14400.142;23187 B14400.225;23474 B14400.156;30851 B14400.188;31278 B14400.158;30851 B14400.189;31278 B14400.160;37999 B14400.190;38124 B14400.162;30855 B14400.191;31282 B14400.164;38000 B14400.192;38125 B14400.166;38000 B14400.193;38125 B14400.168;43714 B14400.194;43728 B14400.170;44090 B14400.195;44143 B14400.172;44510 B14400.196;44565 B14400.174;44510 B14400.197;44565 B14400.176;44712 B14400.198;44758 B14400.178;44513 B14400.199;44568 B14400.180;44713 B14400.200;44759 B14400.182;44713 B14400.201;44759 B14400.184;44775 B14400.202;44793 B14400.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-515597) 67108864, degreeTerms% "12276 1;12279 -1;23192 -1;23476 -1;30851 -1;31278 -1;30857 -1;31284 -1;37999 -1;38124 -1;30860 -1;31287 -1;38000 -1;38125 -1;38006 -1;38129 -1;43714 -1;43728 -1;44096 -1;44144 -1;44510 -1;44565 -1;44514 -1;44569 -1;44712 -1;44758 -1;44516 -1;44571 -1;44713 -1;44759 -1;44716 -1;44762 -1;44775 -1;44793 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12279 B14400.237;23192 B14400.247;23476 B14400.157;30851 B14400.188;31278 B14400.158;30857 B14400.205;31284 B14400.161;37999 B14400.190;38124 B14400.162;30860 B14400.206;31287 B14400.165;38000 B14400.192;38125 B14400.166;38006 B14400.207;38129 B14400.169;43714 B14400.194;43728 B14400.170;44096 B14400.226;44144 B14400.173;44510 B14400.196;44565 B14400.174;44514 B14400.209;44569 B14400.177;44712 B14400.198;44758 B14400.178;44516 B14400.210;44571 B14400.181;44713 B14400.200;44759 B14400.182;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-515597) 67108864, degreeTerms% "12276 1;12279 -1;23192 -1;23476 -1;30851 -1;31278 -1;30857 -1;31284 -1;37999 -1;38124 -1;30860 -1;31287 -1;38000 -1;38125 -1;38006 -1;38129 -1;43714 -1;43728 -1;44096 -1;44144 -1;44510 -1;44565 -1;44514 -1;44569 -1;44712 -1;44758 -1;44516 -1;44571 -1;44713 -1;44759 -1;44716 -1;44762 -1;44775 -1;44793 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-780205) 33554432, degreeTerms% "12276 1;12278 -1;23198 -1;23481 -1;30855 -1;31282 -1;30860 -2;31287 -2;38000 -2;38125 -2;38006 -1;38129 -1;43714 -1;43728 -1;44105 -1;44147 -1;44513 -1;44568 -1;44516 -2;44571 -2;44713 -2;44759 -2;44716 -1;44762 -1;44775 -1;44793 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12278 B14400.142;23198 B14400.239;23481 B14400.163;30855 B14400.191;31282 B14400.164;30860 B14400.206;31287 B14400.165;38000 B14400.192;38125 B14400.166;30860 B14400.224;31287 B14400.167;38000 B14400.193;38125 B14400.168;38006 B14400.207;38129 B14400.169;43714 B14400.194;43728 B14400.170;44105 B14400.246;44147 B14400.179;44513 B14400.199;44568 B14400.180;44516 B14400.210;44571 B14400.181;44713 B14400.200;44759 B14400.182;44516 B14400.215;44571 B14400.183;44713 B14400.201;44759 B14400.184;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1570705) 67108864, degreeTerms% "12276 1;12277 -1;43656 -1;43811 -1;44090 -1;44143 -1;44096 -2;44144 -2;44510 -2;44565 -2;44514 -1;44569 -1;44712 -1;44758 -1;44105 -1;44147 -1;44513 -1;44568 -1;44516 -2;44571 -2;44713 -2;44759 -2;44716 -1;44762 -1;44775 -1;44793 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12277 B14400.142;43656 B14400.212;43811 B14400.171;44090 B14400.195;44143 B14400.172;44096 B14400.226;44144 B14400.173;44510 B14400.196;44565 B14400.174;44096 B14400.245;44144 B14400.175;44510 B14400.197;44565 B14400.176;44514 B14400.209;44569 B14400.177;44712 B14400.198;44758 B14400.178;44105 B14400.246;44147 B14400.179;44513 B14400.199;44568 B14400.180;44516 B14400.210;44571 B14400.181;44713 B14400.200;44759 B14400.182;44516 B14400.215;44571 B14400.183;44713 B14400.201;44759 B14400.184;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-576335) 67108864, degreeTerms% "03780 1;03781 -1;12285 -1;14464 -4;15736 -2;15764 -4;15908 -4;15937 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03781 B14400.125;12285 B14400.236;14464 B14400.146;14464 B14400.134;15736 B14400.135;14464 B14400.234;15764 B14400.147;15764 B14400.136;15908 B14400.137;14464 B14400.230;15764 B14400.148;15764 B14400.138;15908 B14400.139;15736 B14400.154;15908 B14400.248;15908 B14400.249;15937 B14400.242"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14416 -1;15736 -1;14444 -2;15764 -2;15724 -3;15908 -3;15903 -1;15937 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03783 B14400.250;12258 B14400.142;14416 B14400.127;14444 B14400.143;15724 B14400.129;14444 B14400.144;15724 B14400.131;15724 B14400.251;15903 B14400.243;14464 B14400.146;15736 B14400.135;15764 B14400.147;15908 B14400.137;15764 B14400.148;15908 B14400.139;15908 B14400.248;15937 B14400.242"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14416 -1;15736 -1;14444 -2;15764 -2;15724 -3;15908 -3;15903 -1;15937 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14512
end
