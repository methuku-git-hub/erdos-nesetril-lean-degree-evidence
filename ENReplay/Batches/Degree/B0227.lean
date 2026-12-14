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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P008
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14444 -2;15764 -2;15724 -3;15908 -3;14416 -1;15736 -1;15903 -1;15937 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03783 B14400.250;12258 B14400.142;14416 B14400.127;14444 B14400.143;15724 B14400.129;14444 B14400.144;15724 B14400.131;15724 B14400.251;15903 B14400.243;14464 B14400.146;15736 B14400.135;15764 B14400.147;15908 B14400.137;15764 B14400.148;15908 B14400.139;15908 B14400.248;15937 B14400.242"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14444 -2;15764 -2;15724 -3;15908 -3;14416 -1;15736 -1;15903 -1;15937 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-24015) 4194304, degreeTerms% "12282 1;12285 -1;21620 -1;23477 -4;31280 -2;31285 -4;38126 -4;43729 -1;43812 -1;44145 -4;44566 -2;44570 -4;44760 -4;44794 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12285 B14400.142;21620 B14400.155;23477 B14400.156;23477 B14400.157;31280 B14400.158;23477 B14400.252;31285 B14400.160;31285 B14400.161;38126 B14400.162;23477 B14400.253;31285 B14400.164;31285 B14400.165;38126 B14400.166;31280 B14400.167;38126 B14400.254;38126 B14400.255;43729 B14400.170;43812 B14400.171;44145 B14400.172;44145 B14400.173;44566 B14400.174;44145 B14400.256;44570 B14400.176;44570 B14400.177;44760 B14400.178;44145 B14400.257;44570 B14400.180;44570 B14400.181;44760 B14400.182;44566 B14400.183;44760 B14400.258;44760 B14400.259;44794 B14400.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30853 -1;31280 -1;30858 -2;31285 -2;38002 -3;38126 -3;43716 -1;43729 -1;44097 -1;44145 -1;44511 -1;44566 -1;44515 -2;44570 -2;44714 -3;44760 -3;44776 -1;44794 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12284 B14400.260;23193 B14400.225;23477 B14400.156;30853 B14400.188;31280 B14400.158;30858 B14400.189;31285 B14400.160;38002 B14400.190;38126 B14400.162;30858 B14400.191;31285 B14400.164;38002 B14400.192;38126 B14400.166;38002 B14400.261;38126 B14400.254;43716 B14400.194;43729 B14400.170;44097 B14400.195;44145 B14400.172;44511 B14400.196;44566 B14400.174;44515 B14400.197;44570 B14400.176;44714 B14400.198;44760 B14400.178;44515 B14400.199;44570 B14400.180;44714 B14400.200;44760 B14400.182;44714 B14400.262;44760 B14400.258;44776 B14400.202;44794 B14400.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30853 -1;31280 -1;30858 -2;31285 -2;38002 -3;38126 -3;43716 -1;43729 -1;44097 -1;44145 -1;44511 -1;44566 -1;44515 -2;44570 -2;44714 -3;44760 -3;44776 -1;44794 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30858 -2;31285 -2;38002 -3;38126 -3;30853 -1;31280 -1;43716 -1;43729 -1;44097 -1;44145 -1;44515 -2;44570 -2;44714 -3;44760 -3;44511 -1;44566 -1;44776 -1;44794 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12284 B14400.260;23193 B14400.225;23477 B14400.156;30853 B14400.188;31280 B14400.158;30858 B14400.189;31285 B14400.160;38002 B14400.190;38126 B14400.162;30858 B14400.191;31285 B14400.164;38002 B14400.192;38126 B14400.166;38002 B14400.261;38126 B14400.254;43716 B14400.194;43729 B14400.170;44097 B14400.195;44145 B14400.172;44511 B14400.196;44566 B14400.174;44515 B14400.197;44570 B14400.176;44714 B14400.198;44760 B14400.178;44515 B14400.199;44570 B14400.180;44714 B14400.200;44760 B14400.182;44714 B14400.262;44760 B14400.258;44776 B14400.202;44794 B14400.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30858 -2;31285 -2;38002 -3;38126 -3;30853 -1;31280 -1;43716 -1;43729 -1;44097 -1;44145 -1;44515 -2;44570 -2;44714 -3;44760 -3;44511 -1;44566 -1;44776 -1;44794 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-515211) 67108864, degreeTerms% "12282 1;12283 -1;43657 -1;43812 -1;44097 -4;44145 -4;44511 -2;44566 -2;44515 -4;44570 -4;44714 -4;44760 -4;44776 -1;44794 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12283 B14400.142;43657 B14400.212;43812 B14400.171;44097 B14400.195;44145 B14400.172;44097 B14400.226;44145 B14400.173;44511 B14400.196;44566 B14400.174;44097 B14400.263;44145 B14400.256;44515 B14400.197;44570 B14400.176;44515 B14400.209;44570 B14400.177;44714 B14400.198;44760 B14400.178;44097 B14400.264;44145 B14400.257;44515 B14400.199;44570 B14400.180;44515 B14400.210;44570 B14400.181;44714 B14400.200;44760 B14400.182;44511 B14400.215;44566 B14400.183;44714 B14400.262;44760 B14400.258;44714 B14400.265;44760 B14400.259;44776 B14400.202;44794 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-15311) 262144, degreeTerms% "12286 1;12291 -1;21685 -1;23501 -1;25142 -1;32082 -1;25155 -2;32155 -2;32121 -2;38146 -2;34778 -1;38446 -1;43749 -1;43863 -1;23512 -1;43743 -1;32106 -1;43770 -1;32182 -2;43857 -2;38170 -2;43917 -2;38470 -1;44848 -1;43890 -1;44883 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12291 B14400.266;21685 B14400.267;23501 B14400.268;25142 B14400.269;32082 B14400.270;25155 B14400.271;32155 B14400.272;32121 B14400.273;38146 B14400.274;25155 B14400.275;32155 B14400.276;32121 B14400.277;38146 B14400.278;34778 B14400.279;38446 B14400.280;43749 B14400.281;43863 B14400.282;23512 B14400.283;43743 B14400.284;32106 B14400.285;43770 B14400.286;32182 B14400.287;43857 B14400.288;38170 B14400.289;43917 B14400.290;32182 B14400.291;43857 B14400.292;38170 B14400.293;43917 B14400.294;38470 B14400.295;44848 B14400.296;43890 B14400.297;44883 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-833899) 67108864, degreeTerms% "12286 1;12290 -1;22050 -1;23501 -1;25177 -1;32082 -1;28256 -2;32155 -2;32200 -2;38146 -2;38233 -1;38446 -1;43834 -1;43863 -1;32038 -1;43743 -1;34793 -1;43770 -1;38252 -2;43857 -2;38492 -2;43917 -2;44813 -1;44848 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12290 B14400.266;22050 B14400.299;23501 B14400.268;25177 B14400.300;32082 B14400.270;28256 B14400.301;32155 B14400.272;32200 B14400.302;38146 B14400.274;28256 B14400.303;32155 B14400.276;32200 B14400.304;38146 B14400.278;38233 B14400.305;38446 B14400.280;43834 B14400.306;43863 B14400.282;32038 B14400.307;43743 B14400.284;34793 B14400.308;43770 B14400.286;38252 B14400.309;43857 B14400.288;38492 B14400.310;43917 B14400.290;38252 B14400.311;43857 B14400.292;38492 B14400.312;43917 B14400.294;44813 B14400.313;44848 B14400.296;44861 B14400.314;44883 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2151701) 67108864, degreeTerms% "12286 1;12289 -1;21704 -1;25142 -1;25177 -1;32082 -1;23522 -2;32121 -2;32200 -2;38146 -2;43730 -1;43749 -1;43834 -1;43863 -1;25191 -1;32106 -1;34793 -1;43770 -1;32209 -2;38170 -2;38492 -2;43917 -2;43848 -1;43890 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12289 B14400.266;21704 B14400.315;25142 B14400.269;25177 B14400.300;32082 B14400.270;23522 B14400.316;32121 B14400.273;32200 B14400.302;38146 B14400.274;23522 B14400.317;32121 B14400.277;32200 B14400.304;38146 B14400.278;43730 B14400.318;43749 B14400.281;43834 B14400.306;43863 B14400.282;25191 B14400.319;32106 B14400.285;34793 B14400.308;43770 B14400.286;32209 B14400.320;38170 B14400.289;38492 B14400.310;43917 B14400.290;32209 B14400.321;38170 B14400.293;38492 B14400.312;43917 B14400.294;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-490447) 16777216, degreeTerms% "12286 1;12288 -1;22075 -1;25155 -1;28256 -1;32155 -1;23522 -1;32121 -1;32200 -1;38146 -1;32050 -1;34778 -1;38233 -1;38446 -1;43730 -1;43749 -1;43834 -1;43863 -1;28279 -1;32182 -1;38252 -1;43857 -1;32209 -1;38170 -1;38492 -1;43917 -1;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43890 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12288 B14400.323;22075 B14400.324;25155 B14400.271;28256 B14400.301;32155 B14400.272;23522 B14400.316;32121 B14400.273;32200 B14400.302;38146 B14400.274;32050 B14400.325;34778 B14400.279;38233 B14400.305;38446 B14400.280;43730 B14400.318;43749 B14400.281;43834 B14400.306;43863 B14400.282;28279 B14400.326;32182 B14400.287;38252 B14400.309;43857 B14400.288;32209 B14400.320;38170 B14400.289;38492 B14400.310;43917 B14400.290;38245 B14400.327;38470 B14400.295;44813 B14400.313;44848 B14400.296;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-490447) 16777216, degreeTerms% "12286 1;12288 -1;22075 -1;25155 -1;28256 -1;32155 -1;23522 -1;32121 -1;32200 -1;38146 -1;32050 -1;34778 -1;38233 -1;38446 -1;43730 -1;43749 -1;43834 -1;43863 -1;28279 -1;32182 -1;38252 -1;43857 -1;32209 -1;38170 -1;38492 -1;43917 -1;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43890 -1;44861 -1;44883 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-293827) 8388608, degreeTerms% "12286 1;12287 -1;22072 -1;23512 -1;32038 -1;43743 -1;25191 -1;32106 -1;34793 -1;43770 -1;28279 -2;32182 -2;38252 -2;43857 -2;32209 -2;38170 -2;38492 -2;43917 -2;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43890 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12287 B14400.266;22072 B14400.328;23512 B14400.283;32038 B14400.307;43743 B14400.284;25191 B14400.319;32106 B14400.285;34793 B14400.308;43770 B14400.286;28279 B14400.326;32182 B14400.287;38252 B14400.309;43857 B14400.288;32209 B14400.320;38170 B14400.289;38492 B14400.310;43917 B14400.290;28279 B14400.329;32182 B14400.291;38252 B14400.311;43857 B14400.292;32209 B14400.321;38170 B14400.293;38492 B14400.312;43917 B14400.294;38245 B14400.327;38470 B14400.295;44813 B14400.313;44848 B14400.296;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-270477) 8388608, degreeTerms% "12292 1;12297 -1;21686 -1;23502 -1;25139 -1;32083 -1;25156 -2;32156 -2;32096 -2;38147 -2;34780 -1;38448 -1;43750 -1;43865 -1;23508 -1;43738 -1;32093 -1;43760 -1;32167 -2;43846 -2;38159 -2;43888 -2;38464 -1;44849 -1;43883 -1;44884 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12297 B14400.266;21686 B14400.267;23502 B14400.268;25139 B14400.269;32083 B14400.270;25156 B14400.271;32156 B14400.272;32096 B14400.273;38147 B14400.274;25156 B14400.275;32156 B14400.276;32096 B14400.277;38147 B14400.278;34780 B14400.279;38448 B14400.280;43750 B14400.281;43865 B14400.282;23508 B14400.283;43738 B14400.284;32093 B14400.285;43760 B14400.286;32167 B14400.287;43846 B14400.330;38159 B14400.289;43888 B14400.290;32167 B14400.291;43846 B14400.331;38159 B14400.293;43888 B14400.294;38464 B14400.295;44849 B14400.296;43883 B14400.297;44884 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (530921) 67108864, degreeTerms% "12292 1;12296 -1;22053 -1;23502 -1;25166 -1;32083 -1;28262 -2;32156 -2;32170 -2;38147 -2;38234 -1;38448 -1;43835 -1;43865 -1;32043 -1;43738 -1;34787 -1;43760 -1;38244 -2;43846 -2;38469 -2;43888 -2;44814 -1;44849 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12296 B14400.266;22053 B14400.299;23502 B14400.268;25166 B14400.300;32083 B14400.270;28262 B14400.301;32156 B14400.272;32170 B14400.302;38147 B14400.274;28262 B14400.303;32156 B14400.276;32170 B14400.304;38147 B14400.278;38234 B14400.305;38448 B14400.280;43835 B14400.306;43865 B14400.282;32043 B14400.307;43738 B14400.284;34787 B14400.308;43760 B14400.286;38244 B14400.332;43846 B14400.330;38469 B14400.310;43888 B14400.290;38244 B14400.333;43846 B14400.331;38469 B14400.312;43888 B14400.294;44814 B14400.313;44849 B14400.296;44856 B14400.314;44884 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3191251) 67108864, degreeTerms% "12292 1;12295 -1;21695 -1;25139 -1;25166 -1;32083 -1;23510 -2;32096 -2;32170 -2;38147 -2;43731 -1;43750 -1;43835 -1;43865 -1;25170 -1;32093 -1;34787 -1;43760 -1;32173 -2;38159 -2;38469 -2;43888 -2;43841 -1;43883 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12295 B14400.266;21695 B14400.315;25139 B14400.269;25166 B14400.300;32083 B14400.270;23510 B14400.316;32096 B14400.273;32170 B14400.302;38147 B14400.274;23510 B14400.317;32096 B14400.277;32170 B14400.304;38147 B14400.278;43731 B14400.318;43750 B14400.281;43835 B14400.306;43865 B14400.282;25170 B14400.319;32093 B14400.285;34787 B14400.308;43760 B14400.286;32173 B14400.320;38159 B14400.289;38469 B14400.310;43888 B14400.290;32173 B14400.321;38159 B14400.293;38469 B14400.312;43888 B14400.294;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1454561) 67108864, degreeTerms% "12292 1;12294 -1;22070 -1;25156 -1;28262 -1;32156 -1;23510 -1;32096 -1;32170 -1;38147 -1;32052 -1;34780 -1;38234 -1;38448 -1;43731 -1;43750 -1;43835 -1;43865 -1;28278 -1;32167 -1;38244 -1;43846 -1;32173 -1;38159 -1;38469 -1;43888 -1;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43883 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12294 B14400.323;22070 B14400.324;25156 B14400.271;28262 B14400.301;32156 B14400.272;23510 B14400.316;32096 B14400.273;32170 B14400.302;38147 B14400.274;32052 B14400.325;34780 B14400.279;38234 B14400.305;38448 B14400.280;43731 B14400.318;43750 B14400.281;43835 B14400.306;43865 B14400.282;28278 B14400.326;32167 B14400.287;38244 B14400.332;43846 B14400.330;32173 B14400.320;38159 B14400.289;38469 B14400.310;43888 B14400.290;38239 B14400.327;38464 B14400.295;44814 B14400.313;44849 B14400.296;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1454561) 67108864, degreeTerms% "12292 1;12294 -1;22070 -1;25156 -1;28262 -1;32156 -1;23510 -1;32096 -1;32170 -1;38147 -1;32052 -1;34780 -1;38234 -1;38448 -1;43731 -1;43750 -1;43835 -1;43865 -1;28278 -1;32167 -1;38244 -1;43846 -1;32173 -1;38159 -1;38469 -1;43888 -1;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43883 -1;44856 -1;44884 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2198903) 67108864, degreeTerms% "12292 1;12293 -1;22069 -1;23508 -1;32043 -1;43738 -1;25170 -1;32093 -1;34787 -1;43760 -1;28278 -2;32167 -2;38244 -2;43846 -2;32173 -2;38159 -2;38469 -2;43888 -2;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43883 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12293 B14400.266;22069 B14400.328;23508 B14400.283;32043 B14400.307;43738 B14400.284;25170 B14400.319;32093 B14400.285;34787 B14400.308;43760 B14400.286;28278 B14400.326;32167 B14400.287;38244 B14400.332;43846 B14400.330;32173 B14400.320;38159 B14400.289;38469 B14400.310;43888 B14400.290;28278 B14400.329;32167 B14400.291;38244 B14400.333;43846 B14400.331;32173 B14400.321;38159 B14400.293;38469 B14400.312;43888 B14400.294;38239 B14400.327;38464 B14400.295;44814 B14400.313;44849 B14400.296;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-490171) 8388608, degreeTerms% "12298 1;12302 -1;21687 -1;23503 -2;25143 -1;32085 -2;25157 -2;32158 -4;32122 -2;38149 -4;34779 -1;38449 -2;43751 -1;43866 -2;43744 -1;43771 -1;43858 -2;43918 -2;44850 -1;44885 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12302 B14400.266;21687 B14400.267;23503 B14400.268;25143 B14400.269;32085 B14400.270;25157 B14400.271;32158 B14400.272;32122 B14400.273;38149 B14400.274;25157 B14400.275;32158 B14400.276;32122 B14400.277;38149 B14400.278;34779 B14400.279;38449 B14400.280;43751 B14400.281;43866 B14400.282;23503 B14400.283;43744 B14400.284;32085 B14400.285;43771 B14400.286;32158 B14400.287;43858 B14400.288;38149 B14400.289;43918 B14400.290;32158 B14400.291;43858 B14400.292;38149 B14400.293;43918 B14400.294;38449 B14400.295;44850 B14400.296;43866 B14400.297;44885 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (56807) 67108864, degreeTerms% "12298 1;12299 -1;22054 -1;23503 -1;25181 -1;32085 -1;28263 -2;32158 -2;32203 -2;38149 -2;38235 -1;38449 -1;43836 -1;43866 -1;32040 -1;43744 -1;34795 -1;43771 -1;38254 -2;43858 -2;38493 -2;43918 -2;44815 -1;44850 -1;44862 -1;44885 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12299 B14400.334;22054 B14400.299;23503 B14400.268;25181 B14400.300;32085 B14400.270;28263 B14400.301;32158 B14400.272;32203 B14400.302;38149 B14400.274;28263 B14400.303;32158 B14400.276;32203 B14400.304;38149 B14400.278;38235 B14400.305;38449 B14400.280;43836 B14400.306;43866 B14400.282;32040 B14400.307;43744 B14400.284;34795 B14400.308;43771 B14400.286;38254 B14400.309;43858 B14400.288;38493 B14400.310;43918 B14400.290;38254 B14400.311;43858 B14400.292;38493 B14400.312;43918 B14400.294;44815 B14400.313;44850 B14400.296;44862 B14400.314;44885 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3620125) 67108864, degreeTerms% "12298 1;12301 -1;21705 -1;25143 -1;25181 -2;32085 -2;23523 -2;32122 -2;32203 -4;38149 -4;43732 -1;43751 -1;43836 -2;43866 -2;34795 -1;43771 -1;38493 -2;43918 -2;44862 -1;44885 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12301 B14400.266;21705 B14400.315;25143 B14400.269;25181 B14400.300;32085 B14400.270;23523 B14400.316;32122 B14400.273;32203 B14400.302;38149 B14400.274;23523 B14400.317;32122 B14400.277;32203 B14400.304;38149 B14400.278;43732 B14400.318;43751 B14400.281;43836 B14400.306;43866 B14400.282;25181 B14400.319;32085 B14400.285;34795 B14400.308;43771 B14400.286;32203 B14400.320;38149 B14400.289;38493 B14400.310;43918 B14400.290;32203 B14400.321;38149 B14400.293;38493 B14400.312;43918 B14400.294;43836 B14400.322;43866 B14400.297;44862 B14400.314;44885 B14400.298"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (31301) 16777216, degreeTerms% "12298 1;12300 -1;22076 -1;25157 -1;28263 -2;32158 -2;23523 -1;32122 -1;32203 -2;38149 -2;32051 -1;34779 -1;38235 -2;38449 -2;43732 -1;43751 -1;43836 -2;43866 -2;38254 -1;43858 -1;38493 -1;43918 -1;44815 -1;44850 -1;44862 -1;44885 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12300 B14400.323;22076 B14400.324;25157 B14400.271;28263 B14400.301;32158 B14400.272;23523 B14400.316;32122 B14400.273;32203 B14400.302;38149 B14400.274;32051 B14400.325;34779 B14400.279;38235 B14400.305;38449 B14400.280;43732 B14400.318;43751 B14400.281;43836 B14400.306;43866 B14400.282;28263 B14400.326;32158 B14400.287;38254 B14400.309;43858 B14400.288;32203 B14400.320;38149 B14400.289;38493 B14400.310;43918 B14400.290;38235 B14400.327;38449 B14400.295;44815 B14400.313;44850 B14400.296;43836 B14400.322;43866 B14400.297;44862 B14400.314;44885 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (31301) 16777216, degreeTerms% "12298 1;12300 -1;22076 -1;25157 -1;28263 -2;32158 -2;23523 -1;32122 -1;32203 -2;38149 -2;32051 -1;34779 -1;38235 -2;38449 -2;43732 -1;43751 -1;43836 -2;43866 -2;38254 -1;43858 -1;38493 -1;43918 -1;44815 -1;44850 -1;44862 -1;44885 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (56807) 67108864, degreeTerms% "12298 1;12299 -1;22054 -1;23503 -1;32040 -1;43744 -1;25181 -1;32085 -1;34795 -1;43771 -1;28263 -2;32158 -2;38254 -2;43858 -2;32203 -2;38149 -2;38493 -2;43918 -2;38235 -1;38449 -1;44815 -1;44850 -1;43836 -1;43866 -1;44862 -1;44885 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12299 B14400.334;22054 B14400.299;23503 B14400.268;25181 B14400.300;32085 B14400.270;28263 B14400.301;32158 B14400.272;32203 B14400.302;38149 B14400.274;28263 B14400.303;32158 B14400.276;32203 B14400.304;38149 B14400.278;38235 B14400.305;38449 B14400.280;43836 B14400.306;43866 B14400.282;32040 B14400.307;43744 B14400.284;34795 B14400.308;43771 B14400.286;38254 B14400.309;43858 B14400.288;38493 B14400.310;43918 B14400.290;38254 B14400.311;43858 B14400.292;38493 B14400.312;43918 B14400.294;44815 B14400.313;44850 B14400.296;44862 B14400.314;44885 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1186821) 67108864, degreeTerms% "12303 1;12308 -1;21689 -1;23504 -1;25147 -1;32087 -1;25162 -2;32160 -2;32124 -2;38151 -2;34783 -1;38451 -1;43752 -1;43868 -1;23514 -1;43745 -1;32108 -1;43774 -1;32184 -2;43861 -2;38172 -2;43919 -2;38472 -1;44851 -1;43892 -1;44886 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12308 B14400.266;21689 B14400.267;23504 B14400.268;25147 B14400.269;32087 B14400.270;25162 B14400.271;32160 B14400.272;32124 B14400.273;38151 B14400.274;25162 B14400.275;32160 B14400.276;32124 B14400.277;38151 B14400.278;34783 B14400.279;38451 B14400.280;43752 B14400.281;43868 B14400.282;23514 B14400.283;43745 B14400.284;32108 B14400.285;43774 B14400.286;32184 B14400.287;43861 B14400.288;38172 B14400.289;43919 B14400.290;32184 B14400.291;43861 B14400.292;38172 B14400.293;43919 B14400.294;38472 B14400.295;44851 B14400.296;43892 B14400.297;44886 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (469423) 33554432, degreeTerms% "12303 1;12307 -1;22051 -1;23504 -1;25178 -1;32087 -1;28257 -2;32160 -2;32201 -2;38151 -2;38235 -1;38451 -1;43836 -1;43868 -1;32033 -1;43745 -1;34791 -1;43774 -1;38251 -2;43861 -2;38487 -2;43919 -2;44816 -1;44851 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12307 B14400.266;22051 B14400.299;23504 B14400.268;25178 B14400.300;32087 B14400.270;28257 B14400.301;32160 B14400.272;32201 B14400.302;38151 B14400.274;28257 B14400.303;32160 B14400.276;32201 B14400.304;38151 B14400.278;38235 B14400.335;38451 B14400.280;43836 B14400.336;43868 B14400.282;32033 B14400.307;43745 B14400.284;34791 B14400.308;43774 B14400.286;38251 B14400.309;43861 B14400.288;38487 B14400.310;43919 B14400.290;38251 B14400.311;43861 B14400.292;38487 B14400.312;43919 B14400.294;44816 B14400.313;44851 B14400.296;44863 B14400.314;44886 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-674433) 67108864, degreeTerms% "12303 1;12306 -1;21706 -1;25147 -1;25178 -1;32087 -1;23524 -2;32124 -2;32201 -2;38151 -2;43733 -1;43752 -1;43836 -1;43868 -1;25185 -1;32108 -1;34791 -1;43774 -1;32206 -2;38172 -2;38487 -2;43919 -2;43849 -1;43892 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12306 B14400.266;21706 B14400.315;25147 B14400.269;25178 B14400.300;32087 B14400.270;23524 B14400.316;32124 B14400.273;32201 B14400.302;38151 B14400.274;23524 B14400.317;32124 B14400.277;32201 B14400.304;38151 B14400.278;43733 B14400.318;43752 B14400.281;43836 B14400.336;43868 B14400.282;25185 B14400.319;32108 B14400.285;34791 B14400.308;43774 B14400.286;32206 B14400.320;38172 B14400.289;38487 B14400.310;43919 B14400.290;32206 B14400.321;38172 B14400.293;38487 B14400.312;43919 B14400.294;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (248095) 67108864, degreeTerms% "12303 1;12305 -1;22077 -1;25162 -1;28257 -1;32160 -1;23524 -1;32124 -1;32201 -1;38151 -1;32053 -1;34783 -1;38235 -1;38451 -1;43733 -1;43752 -1;43836 -1;43868 -1;28270 -1;32184 -1;38251 -1;43861 -1;32206 -1;38172 -1;38487 -1;43919 -1;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12305 B14400.323;22077 B14400.324;25162 B14400.271;28257 B14400.301;32160 B14400.272;23524 B14400.316;32124 B14400.273;32201 B14400.302;38151 B14400.274;32053 B14400.325;34783 B14400.279;38235 B14400.335;38451 B14400.280;43733 B14400.318;43752 B14400.281;43836 B14400.336;43868 B14400.282;28270 B14400.326;32184 B14400.287;38251 B14400.309;43861 B14400.288;32206 B14400.320;38172 B14400.289;38487 B14400.310;43919 B14400.290;38246 B14400.327;38472 B14400.295;44816 B14400.313;44851 B14400.296;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (248095) 67108864, degreeTerms% "12303 1;12305 -1;22077 -1;25162 -1;28257 -1;32160 -1;23524 -1;32124 -1;32201 -1;38151 -1;32053 -1;34783 -1;38235 -1;38451 -1;43733 -1;43752 -1;43836 -1;43868 -1;28270 -1;32184 -1;38251 -1;43861 -1;32206 -1;38172 -1;38487 -1;43919 -1;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;44886 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-74939) 8388608, degreeTerms% "12303 1;12304 -1;22060 -1;23514 -1;32033 -1;43745 -1;25185 -1;32108 -1;34791 -1;43774 -1;28270 -2;32184 -2;38251 -2;43861 -2;32206 -2;38172 -2;38487 -2;43919 -2;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12304 B14400.266;22060 B14400.328;23514 B14400.283;32033 B14400.307;43745 B14400.284;25185 B14400.319;32108 B14400.285;34791 B14400.308;43774 B14400.286;28270 B14400.326;32184 B14400.287;38251 B14400.309;43861 B14400.288;32206 B14400.320;38172 B14400.289;38487 B14400.310;43919 B14400.290;28270 B14400.329;32184 B14400.291;38251 B14400.311;43861 B14400.292;32206 B14400.321;38172 B14400.293;38487 B14400.312;43919 B14400.294;38246 B14400.327;38472 B14400.295;44816 B14400.313;44851 B14400.296;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2212915) 67108864, degreeTerms% "12309 1;12312 -1;21690 -1;23505 -1;25145 -1;32088 -2;25159 -1;32161 -1;38152 -1;25163 -1;32164 -1;32109 -2;38154 -2;34782 -1;38454 -1;43754 -2;43871 -2;23516 -1;43734 -1;32185 -1;43838 -1;32188 -1;43852 -1;38173 -1;43895 -2;38475 -1;44852 -1;44887 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12312 B14400.337;21690 B14400.267;23505 B14400.268;25145 B14400.269;32088 B14400.270;25159 B14400.271;32161 B14400.272;32088 B14400.273;38152 B14400.274;25163 B14400.275;32164 B14400.276;32109 B14400.277;38154 B14400.278;34782 B14400.279;38454 B14400.280;43754 B14400.281;43871 B14400.282;23516 B14400.283;43734 B14400.284;32109 B14400.285;43754 B14400.286;32185 B14400.287;43838 B14400.288;38154 B14400.338;43871 B14400.290;32188 B14400.291;43852 B14400.331;38173 B14400.339;43895 B14400.294;38475 B14400.295;44852 B14400.296;43895 B14400.297;44887 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-653515) 67108864, degreeTerms% "12309 1;12311 -1;22055 -1;23505 -1;25159 -1;32088 -1;28259 -1;32161 -2;38152 -1;28264 -1;32164 -1;32185 -1;38154 -1;38237 -2;38454 -2;43838 -2;43871 -2;32042 -1;43734 -1;34782 -1;43754 -1;38249 -1;43852 -1;38475 -1;43895 -1;44817 -1;44852 -2;44887 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12311 B14400.337;22055 B14400.299;23505 B14400.268;25159 B14400.300;32088 B14400.270;28259 B14400.301;32161 B14400.272;32161 B14400.302;38152 B14400.274;28264 B14400.303;32164 B14400.276;32185 B14400.304;38154 B14400.278;38237 B14400.335;38454 B14400.280;43838 B14400.336;43871 B14400.282;32042 B14400.307;43734 B14400.284;34782 B14400.308;43754 B14400.286;38237 B14400.309;43838 B14400.288;38454 B14400.310;43871 B14400.290;38249 B14400.333;43852 B14400.331;38475 B14400.312;43895 B14400.294;44817 B14400.313;44852 B14400.296;44852 B14400.314;44887 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2212915) 67108864, degreeTerms% "12309 1;12312 -1;21690 -1;25145 -1;25159 -1;32088 -2;23505 -1;32161 -1;38152 -1;23516 -1;32109 -2;32185 -1;38154 -2;43734 -1;43754 -2;43838 -1;43871 -2;25163 -1;34782 -1;32164 -1;38454 -1;32188 -1;38173 -1;38475 -1;43895 -2;43852 -1;44852 -1;44887 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12312 B14400.337;21690 B14400.267;23505 B14400.268;25145 B14400.269;32088 B14400.270;25159 B14400.271;32161 B14400.272;32088 B14400.273;38152 B14400.274;25163 B14400.275;32164 B14400.276;32109 B14400.277;38154 B14400.278;34782 B14400.279;38454 B14400.280;43754 B14400.281;43871 B14400.282;23516 B14400.283;43734 B14400.284;32109 B14400.285;43754 B14400.286;32185 B14400.287;43838 B14400.288;38154 B14400.338;43871 B14400.290;32188 B14400.291;43852 B14400.331;38173 B14400.339;43895 B14400.294;38475 B14400.295;44852 B14400.296;43895 B14400.297;44887 B14400.298"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-653515) 67108864, degreeTerms% "12309 1;12311 -1;22055 -1;25159 -1;28259 -1;32161 -2;23505 -1;32088 -1;38152 -1;32042 -1;34782 -1;38237 -2;38454 -2;43734 -1;43754 -1;43838 -2;43871 -2;28264 -1;32185 -1;32164 -1;38154 -1;38249 -1;38475 -1;44817 -1;44852 -2;43852 -1;43895 -1;44887 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12311 B14400.337;22055 B14400.299;23505 B14400.268;25159 B14400.300;32088 B14400.270;28259 B14400.301;32161 B14400.272;32161 B14400.302;38152 B14400.274;28264 B14400.303;32164 B14400.276;32185 B14400.304;38154 B14400.278;38237 B14400.335;38454 B14400.280;43838 B14400.336;43871 B14400.282;32042 B14400.307;43734 B14400.284;34782 B14400.308;43754 B14400.286;38237 B14400.309;43838 B14400.288;38454 B14400.310;43871 B14400.290;38249 B14400.333;43852 B14400.331;38475 B14400.312;43895 B14400.294;44817 B14400.313;44852 B14400.296;44852 B14400.314;44887 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5849) 524288, degreeTerms% "12309 1;12310 -1;22073 -1;25163 -1;28264 -1;32164 -1;23516 -1;32109 -1;32185 -1;38154 -1;32042 -1;34782 -1;38237 -1;38454 -1;43734 -1;43754 -1;43838 -1;43871 -1;28280 -1;32188 -2;38249 -2;43852 -2;38173 -1;38475 -2;43895 -2;44817 -1;44852 -2;44887 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12310 B14400.337;22073 B14400.340;25163 B14400.275;28264 B14400.303;32164 B14400.276;23516 B14400.317;32109 B14400.277;32185 B14400.304;38154 B14400.278;32042 B14400.325;34782 B14400.279;38237 B14400.335;38454 B14400.280;43734 B14400.318;43754 B14400.281;43838 B14400.336;43871 B14400.282;28280 B14400.341;32188 B14400.291;38249 B14400.333;43852 B14400.331;32188 B14400.321;38173 B14400.339;38475 B14400.312;43895 B14400.294;38249 B14400.327;38475 B14400.295;44817 B14400.313;44852 B14400.296;43852 B14400.322;43895 B14400.297;44852 B14400.314;44887 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5849) 524288, degreeTerms% "12309 1;12310 -1;22073 -1;23516 -1;32042 -1;43734 -1;25163 -1;32109 -1;34782 -1;43754 -1;28264 -1;32185 -1;38237 -1;43838 -1;32164 -1;38154 -1;38454 -1;43871 -1;28280 -1;32188 -2;38249 -2;43852 -2;38173 -1;38475 -2;43895 -2;44817 -1;44852 -2;44887 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12310 B14400.337;22073 B14400.340;25163 B14400.275;28264 B14400.303;32164 B14400.276;23516 B14400.317;32109 B14400.277;32185 B14400.304;38154 B14400.278;32042 B14400.325;34782 B14400.279;38237 B14400.335;38454 B14400.280;43734 B14400.318;43754 B14400.281;43838 B14400.336;43871 B14400.282;28280 B14400.341;32188 B14400.291;38249 B14400.333;43852 B14400.331;32188 B14400.321;38173 B14400.339;38475 B14400.312;43895 B14400.294;38249 B14400.327;38475 B14400.295;44817 B14400.313;44852 B14400.296;43852 B14400.322;43895 B14400.297;44852 B14400.314;44887 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-213681) 16777216, degreeTerms% "12313 1;12318 -1;21691 -1;23506 -1;25148 -1;32090 -1;25160 -2;32162 -2;32118 -2;38156 -2;34781 -1;38452 -1;43755 -1;43872 -1;23517 -1;43741 -1;32111 -1;43765 -1;32186 -2;43851 -2;38175 -2;43906 -2;38473 -1;44853 -1;43896 -1;44888 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12318 B14400.266;21691 B14400.267;23506 B14400.268;25148 B14400.269;32090 B14400.270;25160 B14400.271;32162 B14400.272;32118 B14400.273;38156 B14400.274;25160 B14400.275;32162 B14400.276;32118 B14400.277;38156 B14400.278;34781 B14400.279;38452 B14400.280;43755 B14400.281;43872 B14400.282;23517 B14400.283;43741 B14400.284;32111 B14400.285;43765 B14400.286;32186 B14400.287;43851 B14400.288;38175 B14400.289;43906 B14400.290;32186 B14400.291;43851 B14400.292;38175 B14400.293;43906 B14400.294;38473 B14400.295;44853 B14400.296;43896 B14400.297;44888 B14400.298"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (115569) 67108864, degreeTerms% "12313 1;12317 -1;22056 -1;23506 -1;25180 -1;32090 -1;28260 -2;32162 -2;32196 -2;38156 -2;38236 -1;38452 -1;43839 -1;43872 -1;32044 -1;43741 -1;34797 -1;43765 -1;38248 -2;43851 -2;38484 -2;43906 -2;44818 -1;44853 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12317 B14400.266;22056 B14400.299;23506 B14400.268;25180 B14400.300;32090 B14400.270;28260 B14400.301;32162 B14400.272;32196 B14400.302;38156 B14400.274;28260 B14400.303;32162 B14400.276;32196 B14400.304;38156 B14400.278;38236 B14400.305;38452 B14400.280;43839 B14400.306;43872 B14400.282;32044 B14400.307;43741 B14400.284;34797 B14400.308;43765 B14400.286;38248 B14400.309;43851 B14400.288;38484 B14400.310;43906 B14400.290;38248 B14400.311;43851 B14400.292;38484 B14400.312;43906 B14400.294;44818 B14400.313;44853 B14400.296;44859 B14400.314;44888 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (168857) 67108864, degreeTerms% "12313 1;12316 -1;21702 -1;25148 -1;25180 -1;32090 -1;23520 -2;32118 -2;32196 -2;38156 -2;43735 -1;43755 -1;43839 -1;43872 -1;25190 -1;32111 -1;34797 -1;43765 -1;32199 -2;38175 -2;38484 -2;43906 -2;43853 -1;43896 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12316 B14400.266;21702 B14400.315;25148 B14400.269;25180 B14400.300;32090 B14400.270;23520 B14400.316;32118 B14400.273;32196 B14400.302;38156 B14400.274;23520 B14400.317;32118 B14400.277;32196 B14400.304;38156 B14400.278;43735 B14400.318;43755 B14400.281;43839 B14400.306;43872 B14400.282;25190 B14400.319;32111 B14400.285;34797 B14400.308;43765 B14400.286;32199 B14400.320;38175 B14400.289;38484 B14400.310;43906 B14400.290;32199 B14400.321;38175 B14400.293;38484 B14400.312;43906 B14400.294;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-23591) 2097152, degreeTerms% "12313 1;12315 -1;22061 -1;25160 -1;28260 -1;32162 -1;23520 -1;32118 -1;32196 -1;38156 -1;32035 -1;34781 -1;38236 -1;38452 -1;43735 -1;43755 -1;43839 -1;43872 -1;28271 -1;32186 -1;38248 -1;43851 -1;32199 -1;38175 -1;38484 -1;43906 -1;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;43896 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12315 B14400.323;22061 B14400.324;25160 B14400.271;28260 B14400.301;32162 B14400.272;23520 B14400.316;32118 B14400.273;32196 B14400.302;38156 B14400.274;32035 B14400.325;34781 B14400.279;38236 B14400.305;38452 B14400.280;43735 B14400.318;43755 B14400.281;43839 B14400.306;43872 B14400.282;28271 B14400.342;32186 B14400.287;38248 B14400.309;43851 B14400.288;32199 B14400.320;38175 B14400.289;38484 B14400.310;43906 B14400.290;38247 B14400.327;38473 B14400.295;44818 B14400.313;44853 B14400.296;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-23591) 2097152, degreeTerms% "12313 1;12315 -1;22061 -1;25160 -1;28260 -1;32162 -1;23520 -1;32118 -1;32196 -1;38156 -1;32035 -1;34781 -1;38236 -1;38452 -1;43735 -1;43755 -1;43839 -1;43872 -1;28271 -1;32186 -1;38248 -1;43851 -1;32199 -1;38175 -1;38484 -1;43906 -1;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;43896 -1;44859 -1;44888 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (161733) 16777216, degreeTerms% "12313 1;12314 -1;22074 -1;23517 -1;32044 -1;43741 -1;25190 -1;32111 -1;34797 -1;43765 -1;28271 -2;32186 -2;38248 -2;43851 -2;32199 -2;38175 -2;38484 -2;43906 -2;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;43896 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12314 B14400.266;22074 B14400.328;23517 B14400.283;32044 B14400.307;43741 B14400.284;25190 B14400.319;32111 B14400.285;34797 B14400.308;43765 B14400.286;28271 B14400.342;32186 B14400.287;38248 B14400.309;43851 B14400.288;32199 B14400.320;38175 B14400.289;38484 B14400.310;43906 B14400.290;28271 B14400.341;32186 B14400.291;38248 B14400.311;43851 B14400.292;32199 B14400.321;38175 B14400.293;38484 B14400.312;43906 B14400.294;38247 B14400.327;38473 B14400.295;44818 B14400.313;44853 B14400.296;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-55215) 2097152, degreeTerms% "12319 1;12321 -1;21692 -1;23507 -2;25138 -1;32091 -4;25164 -2;32165 -4;38157 -4;34784 -1;38463 -2;43756 -2;43882 -4;43736 -1;43840 -2;44854 -1;44889 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12321 B14400.337;21692 B14400.267;23507 B14400.268;25138 B14400.269;32091 B14400.270;25164 B14400.271;32165 B14400.272;32091 B14400.273;38157 B14400.274;25164 B14400.275;32165 B14400.276;32091 B14400.277;38157 B14400.278;34784 B14400.279;38463 B14400.280;43756 B14400.281;43882 B14400.282;23507 B14400.283;43736 B14400.284;32091 B14400.285;43756 B14400.286;32165 B14400.287;43840 B14400.330;38157 B14400.338;43882 B14400.290;32165 B14400.291;43840 B14400.331;38157 B14400.339;43882 B14400.294;38463 B14400.295;44854 B14400.296;43882 B14400.297;44889 B14400.298"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;23507 -1;25164 -1;32091 -1;28277 -2;32165 -4;38157 -2;38238 -3;38463 -3;43840 -3;43882 -3;32054 -1;43736 -1;34784 -1;43756 -1;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-55215) 2097152, degreeTerms% "12319 1;12321 -1;21692 -1;25138 -1;25164 -2;32091 -4;23507 -2;32165 -4;38157 -4;43736 -1;43756 -2;43840 -2;43882 -4;34784 -1;38463 -2;44854 -1;44889 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12321 B14400.337;21692 B14400.267;23507 B14400.268;25138 B14400.269;32091 B14400.270;25164 B14400.271;32165 B14400.272;32091 B14400.273;38157 B14400.274;25164 B14400.275;32165 B14400.276;32091 B14400.277;38157 B14400.278;34784 B14400.279;38463 B14400.280;43756 B14400.281;43882 B14400.282;23507 B14400.283;43736 B14400.284;32091 B14400.285;43756 B14400.286;32165 B14400.287;43840 B14400.330;38157 B14400.338;43882 B14400.290;32165 B14400.291;43840 B14400.331;38157 B14400.339;43882 B14400.294;38463 B14400.295;44854 B14400.296;43882 B14400.297;44889 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;25164 -1;28277 -2;32165 -4;23507 -1;32091 -1;38157 -2;32054 -1;34784 -1;38238 -3;38463 -3;43736 -1;43756 -1;43840 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;25164 -1;28277 -2;32165 -4;23507 -1;32091 -1;38157 -2;32054 -1;34784 -1;38238 -3;38463 -3;43736 -1;43756 -1;43840 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;23507 -1;32054 -1;43736 -1;25164 -1;32091 -1;34784 -1;43756 -1;28277 -2;32165 -4;38238 -3;43840 -3;38157 -2;38463 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-250143) 33554432, degreeTerms% "12322 1;12326 -1;21694 -1;23509 -2;25141 -1;32095 -2;25169 -2;32169 -4;32098 -2;38161 -4;34789 -1;38466 -2;43758 -1;43885 -2;43739 -1;43762 -1;43847 -2;43889 -2;44855 -1;44890 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12326 B14400.266;21694 B14400.267;23509 B14400.268;25141 B14400.269;32095 B14400.270;25169 B14400.271;32169 B14400.272;32098 B14400.273;38161 B14400.274;25169 B14400.275;32169 B14400.276;32098 B14400.277;38161 B14400.278;34789 B14400.279;38466 B14400.280;43758 B14400.281;43885 B14400.282;23509 B14400.283;43739 B14400.284;32095 B14400.285;43762 B14400.286;32169 B14400.287;43847 B14400.330;38161 B14400.289;43889 B14400.290;32169 B14400.291;43847 B14400.331;38161 B14400.293;43889 B14400.294;38466 B14400.295;44855 B14400.296;43885 B14400.297;44890 B14400.298"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (110289) 67108864, degreeTerms% "12322 1;12323 -1;22059 -1;23509 -1;25167 -1;32095 -1;28269 -2;32169 -2;32171 -2;38161 -2;38241 -1;38466 -1;43843 -1;43885 -1;32036 -1;43739 -1;34786 -1;43762 -1;38242 -2;43847 -2;38467 -2;43889 -2;44820 -1;44855 -1;44857 -1;44890 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12323 B14400.334;22059 B14400.299;23509 B14400.268;25167 B14400.300;32095 B14400.270;28269 B14400.301;32169 B14400.272;32171 B14400.302;38161 B14400.274;28269 B14400.303;32169 B14400.276;32171 B14400.304;38161 B14400.278;38241 B14400.305;38466 B14400.280;43843 B14400.306;43885 B14400.282;32036 B14400.307;43739 B14400.284;34786 B14400.308;43762 B14400.286;38242 B14400.332;43847 B14400.330;38467 B14400.310;43889 B14400.290;38242 B14400.333;43847 B14400.331;38467 B14400.312;43889 B14400.294;44820 B14400.313;44855 B14400.296;44857 B14400.314;44890 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (602595) 67108864, degreeTerms% "12322 1;12325 -1;21696 -1;25141 -1;25167 -2;32095 -2;23511 -2;32098 -2;32171 -4;38161 -4;43737 -1;43758 -1;43843 -2;43885 -2;34786 -1;43762 -1;38467 -2;43889 -2;44857 -1;44890 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12325 B14400.266;21696 B14400.315;25141 B14400.269;25167 B14400.300;32095 B14400.270;23511 B14400.316;32098 B14400.273;32171 B14400.302;38161 B14400.274;23511 B14400.317;32098 B14400.277;32171 B14400.304;38161 B14400.278;43737 B14400.318;43758 B14400.281;43843 B14400.306;43885 B14400.282;25167 B14400.319;32095 B14400.285;34786 B14400.308;43762 B14400.286;32171 B14400.320;38161 B14400.289;38467 B14400.310;43889 B14400.290;32171 B14400.321;38161 B14400.293;38467 B14400.312;43889 B14400.294;43843 B14400.322;43885 B14400.297;44857 B14400.314;44890 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-78139) 8388608, degreeTerms% "12322 1;12324 -1;22071 -1;25169 -1;28269 -2;32169 -2;23511 -1;32098 -1;32171 -2;38161 -2;32055 -1;34789 -1;38241 -2;38466 -2;43737 -1;43758 -1;43843 -2;43885 -2;38242 -1;43847 -1;38467 -1;43889 -1;44820 -1;44855 -1;44857 -1;44890 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12324 B14400.323;22071 B14400.324;25169 B14400.271;28269 B14400.301;32169 B14400.272;23511 B14400.316;32098 B14400.273;32171 B14400.302;38161 B14400.274;32055 B14400.325;34789 B14400.279;38241 B14400.305;38466 B14400.280;43737 B14400.318;43758 B14400.281;43843 B14400.306;43885 B14400.282;28269 B14400.326;32169 B14400.287;38242 B14400.332;43847 B14400.330;32171 B14400.320;38161 B14400.289;38467 B14400.310;43889 B14400.290;38241 B14400.327;38466 B14400.295;44820 B14400.313;44855 B14400.296;43843 B14400.322;43885 B14400.297;44857 B14400.314;44890 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-78139) 8388608, degreeTerms% "12322 1;12324 -1;22071 -1;25169 -1;28269 -2;32169 -2;23511 -1;32098 -1;32171 -2;38161 -2;32055 -1;34789 -1;38241 -2;38466 -2;43737 -1;43758 -1;43843 -2;43885 -2;38242 -1;43847 -1;38467 -1;43889 -1;44820 -1;44855 -1;44857 -1;44890 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (110289) 67108864, degreeTerms% "12322 1;12323 -1;22059 -1;23509 -1;32036 -1;43739 -1;25167 -1;32095 -1;34786 -1;43762 -1;28269 -2;32169 -2;38242 -2;43847 -2;32171 -2;38161 -2;38467 -2;43889 -2;38241 -1;38466 -1;44820 -1;44855 -1;43843 -1;43885 -1;44857 -1;44890 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12323 B14400.334;22059 B14400.299;23509 B14400.268;25167 B14400.300;32095 B14400.270;28269 B14400.301;32169 B14400.272;32171 B14400.302;38161 B14400.274;28269 B14400.303;32169 B14400.276;32171 B14400.304;38161 B14400.278;38241 B14400.305;38466 B14400.280;43843 B14400.306;43885 B14400.282;32036 B14400.307;43739 B14400.284;34786 B14400.308;43762 B14400.286;38242 B14400.332;43847 B14400.330;38467 B14400.310;43889 B14400.290;38242 B14400.333;43847 B14400.331;38467 B14400.312;43889 B14400.294;44820 B14400.313;44855 B14400.296;44857 B14400.314;44890 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-493393) 33554432, degreeTerms% "12327 1;12331 -1;21701 -1;23518 -2;25153 -1;32117 -2;25189 -2;32195 -4;32127 -2;38180 -4;34798 -1;38481 -2;43763 -1;43903 -2;43747 -1;43775 -1;43862 -2;43920 -2;44858 -1;44891 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12331 B14400.266;21701 B14400.267;23518 B14400.268;25153 B14400.269;32117 B14400.270;25189 B14400.271;32195 B14400.272;32127 B14400.273;38180 B14400.274;25189 B14400.275;32195 B14400.276;32127 B14400.277;38180 B14400.278;34798 B14400.279;38481 B14400.280;43763 B14400.281;43903 B14400.282;23518 B14400.283;43747 B14400.284;32117 B14400.285;43775 B14400.286;32195 B14400.287;43862 B14400.330;38180 B14400.289;43920 B14400.290;32195 B14400.291;43862 B14400.331;38180 B14400.293;43920 B14400.294;38481 B14400.295;44858 B14400.296;43903 B14400.297;44891 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-559985) 67108864, degreeTerms% "12327 1;12328 -1;22057 -1;23518 -1;25182 -1;32117 -1;28265 -2;32195 -2;32204 -2;38180 -2;38245 -1;38481 -1;43848 -1;43903 -1;32032 -1;43747 -1;34790 -1;43775 -1;38250 -2;43862 -2;38485 -2;43920 -2;44821 -1;44858 -1;44864 -1;44891 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12328 B14400.334;22057 B14400.299;23518 B14400.268;25182 B14400.300;32117 B14400.270;28265 B14400.301;32195 B14400.272;32204 B14400.302;38180 B14400.274;28265 B14400.303;32195 B14400.276;32204 B14400.304;38180 B14400.278;38245 B14400.335;38481 B14400.280;43848 B14400.336;43903 B14400.282;32032 B14400.307;43747 B14400.284;34790 B14400.308;43775 B14400.286;38250 B14400.332;43862 B14400.330;38485 B14400.310;43920 B14400.290;38250 B14400.333;43862 B14400.331;38485 B14400.312;43920 B14400.294;44821 B14400.313;44858 B14400.296;44864 B14400.314;44891 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-529301) 33554432, degreeTerms% "12327 1;12330 -1;21707 -1;25153 -1;25182 -2;32117 -2;23525 -2;32127 -2;32204 -4;38180 -4;43740 -1;43763 -1;43848 -2;43903 -2;34790 -1;43775 -1;38485 -2;43920 -2;44864 -1;44891 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12330 B14400.266;21707 B14400.315;25153 B14400.269;25182 B14400.300;32117 B14400.270;23525 B14400.316;32127 B14400.273;32204 B14400.302;38180 B14400.274;23525 B14400.317;32127 B14400.277;32204 B14400.304;38180 B14400.278;43740 B14400.318;43763 B14400.281;43848 B14400.336;43903 B14400.282;25182 B14400.319;32117 B14400.285;34790 B14400.308;43775 B14400.286;32204 B14400.320;38180 B14400.289;38485 B14400.310;43920 B14400.290;32204 B14400.321;38180 B14400.293;38485 B14400.312;43920 B14400.294;43848 B14400.343;43903 B14400.297;44864 B14400.314;44891 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (58719) 67108864, degreeTerms% "12327 1;12329 -1;22078 -1;25189 -1;28265 -2;32195 -2;23525 -1;32127 -1;32204 -2;38180 -2;32056 -1;34798 -1;38245 -2;38481 -2;43740 -1;43763 -1;43848 -2;43903 -2;38250 -1;43862 -1;38485 -1;43920 -1;44821 -1;44858 -1;44864 -1;44891 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12329 B14400.323;22078 B14400.324;25189 B14400.271;28265 B14400.301;32195 B14400.272;23525 B14400.316;32127 B14400.273;32204 B14400.302;38180 B14400.274;32056 B14400.325;34798 B14400.279;38245 B14400.335;38481 B14400.280;43740 B14400.318;43763 B14400.281;43848 B14400.336;43903 B14400.282;28265 B14400.326;32195 B14400.287;38250 B14400.332;43862 B14400.330;32204 B14400.320;38180 B14400.289;38485 B14400.310;43920 B14400.290;38245 B14400.344;38481 B14400.295;44821 B14400.313;44858 B14400.296;43848 B14400.343;43903 B14400.297;44864 B14400.314;44891 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (58719) 67108864, degreeTerms% "12327 1;12329 -1;22078 -1;25189 -1;28265 -2;32195 -2;23525 -1;32127 -1;32204 -2;38180 -2;32056 -1;34798 -1;38245 -2;38481 -2;43740 -1;43763 -1;43848 -2;43903 -2;38250 -1;43862 -1;38485 -1;43920 -1;44821 -1;44858 -1;44864 -1;44891 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-559985) 67108864, degreeTerms% "12327 1;12328 -1;22057 -1;23518 -1;32032 -1;43747 -1;25182 -1;32117 -1;34790 -1;43775 -1;28265 -2;32195 -2;38250 -2;43862 -2;32204 -2;38180 -2;38485 -2;43920 -2;38245 -1;38481 -1;44821 -1;44858 -1;43848 -1;43903 -1;44864 -1;44891 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12328 B14400.334;22057 B14400.299;23518 B14400.268;25182 B14400.300;32117 B14400.270;28265 B14400.301;32195 B14400.272;32204 B14400.302;38180 B14400.274;28265 B14400.303;32195 B14400.276;32204 B14400.304;38180 B14400.278;38245 B14400.335;38481 B14400.280;43848 B14400.336;43903 B14400.282;32032 B14400.307;43747 B14400.284;34790 B14400.308;43775 B14400.286;38250 B14400.332;43862 B14400.330;38485 B14400.310;43920 B14400.290;38250 B14400.333;43862 B14400.331;38485 B14400.312;43920 B14400.294;44821 B14400.313;44858 B14400.296;44864 B14400.314;44891 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-475889) 33554432, degreeTerms% "12332 1;12334 -1;21703 -1;23521 -2;25154 -1;32120 -4;25184 -2;32197 -4;38181 -4;34792 -1;38482 -2;43766 -2;43907 -4;43742 -1;43853 -2;44860 -1;44892 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12334 B14400.337;21703 B14400.267;23521 B14400.268;25154 B14400.269;32120 B14400.270;25184 B14400.271;32197 B14400.272;32120 B14400.273;38181 B14400.274;25184 B14400.275;32197 B14400.276;32120 B14400.277;38181 B14400.278;34792 B14400.279;38482 B14400.280;43766 B14400.281;43907 B14400.282;23521 B14400.283;43742 B14400.284;32120 B14400.285;43766 B14400.286;32197 B14400.287;43853 B14400.288;38181 B14400.338;43907 B14400.290;32197 B14400.291;43853 B14400.292;38181 B14400.339;43907 B14400.294;38482 B14400.295;44860 B14400.296;43907 B14400.297;44892 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -1;22062 -1;23521 -1;25184 -1;32120 -1;28267 -2;32197 -4;38181 -2;38247 -3;38482 -3;43853 -3;43907 -3;32037 -1;43742 -1;34792 -1;43766 -1;44822 -1;44860 -2;44892 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12333 B14400.334;22062 B14400.299;23521 B14400.268;25184 B14400.300;32120 B14400.270;28267 B14400.301;32197 B14400.272;32197 B14400.302;38181 B14400.274;28267 B14400.303;32197 B14400.276;32197 B14400.304;38181 B14400.278;38247 B14400.335;38482 B14400.280;43853 B14400.336;43907 B14400.282;32037 B14400.307;43742 B14400.284;34792 B14400.308;43766 B14400.286;38247 B14400.309;43853 B14400.288;38482 B14400.310;43907 B14400.290;38247 B14400.311;43853 B14400.292;38482 B14400.312;43907 B14400.294;44822 B14400.313;44860 B14400.296;44860 B14400.314;44892 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14576
end
