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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import ENReplay.Keys.P002
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows13952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 -1;44071 -1;44098 -1;44135 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11945 B13824.263;21978 B13824.264;23241 B13824.217;25094 B13824.248;30891 B13824.218;28129 B13824.265;30975 B13824.221;34758 B13824.250;37873 B13824.222;28129 B13824.266;30975 B13824.225;34758 B13824.252;37873 B13824.226;37852 B13824.267;38010 B13824.229;43644 B13824.254;43658 B13824.230;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;38371 B13824.269;43948 B13824.237;38637 B13824.258;44009 B13824.238;38371 B13824.270;43948 B13824.241;38637 B13824.260;44009 B13824.242;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (556455) 33554432, degreeTerms% "11943 1;11944 -1;23213 -1;43736 -1;23580 -1;43818 -1;31646 -3;43840 -3;32444 -3;43897 -3;38371 -3;43948 -3;38637 -3;44009 -3;44042 -1;44071 -1;44098 -1;44135 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11944 B13824.214;23213 B13824.272;43736 B13824.231;23580 B13824.255;43818 B13824.232;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;31646 B13824.273;43840 B13824.235;32444 B13824.257;43897 B13824.236;38371 B13824.269;43948 B13824.237;38637 B13824.258;44009 B13824.238;31646 B13824.274;43840 B13824.239;32444 B13824.259;43897 B13824.240;38371 B13824.270;43948 B13824.241;38637 B13824.260;44009 B13824.242;38371 B13824.275;43948 B13824.243;38637 B13824.261;44009 B13824.244;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (778665) 67108864, degreeTerms% "11948 1;11952 -1;21559 -1;23219 -1;23243 -3;30893 -3;30977 -3;37875 -3;38012 -1;43660 -1;43731 -1;43819 -1;43841 -3;43898 -3;43949 -3;44010 -3;44072 -1;44136 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11952 B13824.214;21559 B13824.215;23219 B13824.216;23243 B13824.217;30893 B13824.218;23243 B13824.219;30893 B13824.220;30977 B13824.221;37875 B13824.222;23243 B13824.223;30893 B13824.224;30977 B13824.225;37875 B13824.226;30977 B13824.227;37875 B13824.228;38012 B13824.229;43660 B13824.230;43731 B13824.231;43819 B13824.232;43841 B13824.233;43898 B13824.234;43841 B13824.235;43898 B13824.236;43949 B13824.237;44010 B13824.238;43841 B13824.239;43898 B13824.240;43949 B13824.241;44010 B13824.242;43949 B13824.243;44010 B13824.244;44072 B13824.245;44136 B13824.246"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-584533) 33554432, degreeTerms% "11948 1;11951 -1;21670 -1;23219 -1;25099 -3;30893 -3;34762 -3;37875 -3;43645 -1;43660 -1;23582 -1;43819 -1;32446 -3;43898 -3;38639 -3;44010 -3;44100 -1;44136 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11951 B13824.214;21670 B13824.247;23219 B13824.216;25099 B13824.248;30893 B13824.218;25099 B13824.249;30893 B13824.220;34762 B13824.250;37875 B13824.222;25099 B13824.251;30893 B13824.224;34762 B13824.252;37875 B13824.226;34762 B13824.253;37875 B13824.228;43645 B13824.254;43660 B13824.230;23582 B13824.255;43819 B13824.232;32446 B13824.256;43898 B13824.234;32446 B13824.257;43898 B13824.236;38639 B13824.258;44010 B13824.238;32446 B13824.259;43898 B13824.240;38639 B13824.260;44010 B13824.242;38639 B13824.261;44010 B13824.244;44100 B13824.262;44136 B13824.246"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;11950 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;38012 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;44010 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11950 B13824.263;21979 B13824.264;23243 B13824.217;25099 B13824.248;30893 B13824.218;28130 B13824.265;30977 B13824.221;34762 B13824.250;37875 B13824.222;28130 B13824.266;30977 B13824.225;34762 B13824.252;37875 B13824.226;37853 B13824.267;38012 B13824.229;43645 B13824.254;43660 B13824.230;31633 B13824.276;43841 B13824.233;32446 B13824.256;43898 B13824.234;38373 B13824.269;43949 B13824.237;38639 B13824.258;44010 B13824.238;38373 B13824.270;43949 B13824.241;38639 B13824.260;44010 B13824.242;44044 B13824.271;44072 B13824.245;44100 B13824.262;44136 B13824.246"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;11950 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;38012 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;44010 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;11950 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;38012 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;44010 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (290607) 8388608, degreeTerms% "11948 1;11949 -1;23202 -1;43731 -1;23582 -1;43819 -1;31633 -3;43841 -3;32446 -3;43898 -3;38373 -3;43949 -3;38639 -3;44010 -3;44044 -1;44072 -1;44100 -1;44136 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11949 B13824.214;23202 B13824.272;43731 B13824.231;23582 B13824.255;43819 B13824.232;31633 B13824.276;43841 B13824.233;32446 B13824.256;43898 B13824.234;31633 B13824.277;43841 B13824.235;32446 B13824.257;43898 B13824.236;38373 B13824.269;43949 B13824.237;38639 B13824.258;44010 B13824.238;31633 B13824.278;43841 B13824.239;32446 B13824.259;43898 B13824.240;38373 B13824.270;43949 B13824.241;38639 B13824.260;44010 B13824.242;38373 B13824.275;43949 B13824.243;38639 B13824.261;44010 B13824.244;44044 B13824.271;44072 B13824.245;44100 B13824.262;44136 B13824.246"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-286881) 16777216, degreeTerms% "02309 1;02310 -1;11958 -1;12454 -1;13042 -1;13203 -1;13069 -2;13247 -2;13847 -2;14123 -2;13902 -1;14178 -1;14340 -1;14432 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02310 B13824.184;11958 B13824.185;12454 B13824.186;13042 B13824.187;13203 B13824.188;13069 B13824.189;13247 B13824.190;13847 B13824.191;14123 B13824.192;13069 B13824.193;13247 B13824.194;13847 B13824.195;14123 B13824.196;13902 B13824.197;14178 B13824.198;14340 B13824.199;14432 B13824.200"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-352637) 67108864, degreeTerms% "02309 1;02320 -1;04654 -1;12454 -1;06831 -1;13203 -1;06876 -2;13247 -2;09377 -2;14123 -2;09414 -1;14178 -1;12246 -1;14432 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02320 B13824.184;04654 B13824.201;06831 B13824.202;06876 B13824.203;09377 B13824.204;06876 B13824.205;09377 B13824.206;09414 B13824.207;12246 B13824.208;12454 B13824.186;13203 B13824.188;13247 B13824.190;14123 B13824.192;13247 B13824.194;14123 B13824.196;14178 B13824.198;14432 B13824.200"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-570045) 33554432, degreeTerms% "02309 1;02316 -1;05896 -1;13042 -1;06831 -1;13203 -1;08929 -2;13847 -2;09377 -2;14123 -2;12150 -1;14340 -1;12246 -1;14432 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02316 B13824.184;05896 B13824.210;06831 B13824.202;08929 B13824.211;09377 B13824.204;08929 B13824.212;09377 B13824.206;12150 B13824.213;12246 B13824.208;13042 B13824.187;13203 B13824.188;13847 B13824.191;14123 B13824.192;13847 B13824.195;14123 B13824.196;14340 B13824.199;14432 B13824.200"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-921197) 67108864, degreeTerms% "02309 1;02312 -1;05919 -1;13069 -1;06876 -1;13247 -1;08929 -1;13847 -1;09377 -1;14123 -1;08977 -1;13902 -1;09414 -1;14178 -1;12150 -1;14340 -1;12246 -1;14432 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02312 B13824.279;05919 B13824.280;06876 B13824.203;08929 B13824.211;09377 B13824.204;08977 B13824.281;09414 B13824.207;12150 B13824.213;12246 B13824.208;13069 B13824.189;13247 B13824.190;13847 B13824.191;14123 B13824.192;13902 B13824.197;14178 B13824.198;14340 B13824.199;14432 B13824.200"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-921197) 67108864, degreeTerms% "02309 1;02312 -1;05919 -1;13069 -1;06876 -1;13247 -1;08929 -1;13847 -1;09377 -1;14123 -1;08977 -1;13902 -1;09414 -1;14178 -1;12150 -1;14340 -1;12246 -1;14432 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (419369) 16777216, degreeTerms% "11953 1;11958 -1;21560 -1;23220 -1;23244 -1;30894 -1;23247 -2;30895 -2;30979 -2;37876 -2;30982 -1;37878 -1;38014 -1;43662 -1;43738 -1;43822 -1;43844 -1;43899 -1;43846 -2;43900 -2;43950 -2;44011 -2;43951 -1;44012 -1;44073 -1;44137 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11958 B13824.214;21560 B13824.215;23220 B13824.216;23244 B13824.217;30894 B13824.218;23247 B13824.219;30895 B13824.220;30979 B13824.221;37876 B13824.222;23247 B13824.223;30895 B13824.224;30979 B13824.225;37876 B13824.226;30982 B13824.227;37878 B13824.228;38014 B13824.229;43662 B13824.230;43738 B13824.231;43822 B13824.232;43844 B13824.233;43899 B13824.234;43846 B13824.235;43900 B13824.236;43950 B13824.237;44011 B13824.238;43846 B13824.239;43900 B13824.240;43950 B13824.241;44011 B13824.242;43951 B13824.243;44012 B13824.244;44073 B13824.245;44137 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-938313) 33554432, degreeTerms% "11953 1;11957 -1;21668 -1;23220 -1;25087 -1;30894 -1;25095 -2;30895 -2;34752 -2;37876 -2;34759 -1;37878 -1;43646 -1;43662 -1;23576 -1;43822 -1;32421 -1;43899 -1;32430 -2;43900 -2;38614 -2;44011 -2;38631 -1;44012 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11957 B13824.214;21668 B13824.247;23220 B13824.216;25087 B13824.248;30894 B13824.218;25095 B13824.249;30895 B13824.220;34752 B13824.250;37876 B13824.222;25095 B13824.251;30895 B13824.224;34752 B13824.252;37876 B13824.226;34759 B13824.253;37878 B13824.228;43646 B13824.254;43662 B13824.230;23576 B13824.255;43822 B13824.232;32421 B13824.256;43899 B13824.234;32430 B13824.257;43900 B13824.236;38614 B13824.258;44011 B13824.238;32430 B13824.259;43900 B13824.240;38614 B13824.260;44011 B13824.242;38631 B13824.261;44012 B13824.244;44091 B13824.262;44137 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-218917) 67108864, degreeTerms% "11953 1;11956 -1;21961 -1;23244 -1;25087 -1;30894 -1;28114 -2;30979 -2;34752 -2;37876 -2;37855 -1;38014 -1;43646 -1;43662 -1;31637 -1;43844 -1;32421 -1;43899 -1;38356 -2;43950 -2;38614 -2;44011 -2;44035 -1;44073 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11956 B13824.214;21961 B13824.264;23244 B13824.217;25087 B13824.248;30894 B13824.218;28114 B13824.265;30979 B13824.221;34752 B13824.250;37876 B13824.222;28114 B13824.266;30979 B13824.225;34752 B13824.252;37876 B13824.226;37855 B13824.267;38014 B13824.229;43646 B13824.254;43662 B13824.230;31637 B13824.268;43844 B13824.233;32421 B13824.256;43899 B13824.234;38356 B13824.269;43950 B13824.237;38614 B13824.258;44011 B13824.238;38356 B13824.270;43950 B13824.241;38614 B13824.260;44011 B13824.242;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (82943) 8388608, degreeTerms% "11953 1;11955 -1;21980 -1;23247 -1;25095 -1;30895 -1;28114 -1;30979 -1;34752 -1;37876 -1;28131 -1;30982 -1;34759 -1;37878 -1;37855 -1;38014 -1;43646 -1;43662 -1;31641 -1;43846 -1;32430 -1;43900 -1;38356 -1;43950 -1;38614 -1;44011 -1;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11955 B13824.282;21980 B13824.283;23247 B13824.219;25095 B13824.249;30895 B13824.220;28114 B13824.265;30979 B13824.221;34752 B13824.250;37876 B13824.222;28131 B13824.284;30982 B13824.227;34759 B13824.253;37878 B13824.228;37855 B13824.267;38014 B13824.229;43646 B13824.254;43662 B13824.230;31641 B13824.273;43846 B13824.235;32430 B13824.257;43900 B13824.236;38356 B13824.269;43950 B13824.237;38614 B13824.258;44011 B13824.238;38365 B13824.275;43951 B13824.243;38631 B13824.261;44012 B13824.244;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (82943) 8388608, degreeTerms% "11953 1;11955 -1;21980 -1;23247 -1;25095 -1;30895 -1;28114 -1;30979 -1;34752 -1;37876 -1;28131 -1;30982 -1;34759 -1;37878 -1;37855 -1;38014 -1;43646 -1;43662 -1;31641 -1;43846 -1;32430 -1;43900 -1;38356 -1;43950 -1;38614 -1;44011 -1;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 -1;44091 -1;44137 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4007027) 67108864, degreeTerms% "11953 1;11954 -1;23210 -1;43738 -1;23576 -1;43822 -1;31637 -1;43844 -1;32421 -1;43899 -1;31641 -2;43846 -2;32430 -2;43900 -2;38356 -2;43950 -2;38614 -2;44011 -2;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11954 B13824.214;23210 B13824.272;43738 B13824.231;23576 B13824.255;43822 B13824.232;31637 B13824.268;43844 B13824.233;32421 B13824.256;43899 B13824.234;31641 B13824.273;43846 B13824.235;32430 B13824.257;43900 B13824.236;38356 B13824.269;43950 B13824.237;38614 B13824.258;44011 B13824.238;31641 B13824.274;43846 B13824.239;32430 B13824.259;43900 B13824.240;38356 B13824.270;43950 B13824.241;38614 B13824.260;44011 B13824.242;38365 B13824.275;43951 B13824.243;38631 B13824.261;44012 B13824.244;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1787959) 33554432, degreeTerms% "02373 1;02374 -1;11964 -1;12469 -1;13080 -2;13307 -2;13953 -1;14229 -1;13122 -1;13314 -1;13959 -2;14235 -2;14384 -1;14476 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02374 B13824.184;11964 B13824.185;12469 B13824.186;13080 B13824.285;13307 B13824.188;13080 B13824.286;13307 B13824.190;13953 B13824.191;14229 B13824.192;13122 B13824.193;13314 B13824.194;13959 B13824.195;14235 B13824.196;13959 B13824.197;14235 B13824.198;14384 B13824.199;14476 B13824.200"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1366395) 67108864, degreeTerms% "02373 1;02384 -1;04680 -1;12469 -1;06948 -2;13307 -2;09445 -1;14229 -1;06961 -1;13314 -1;09450 -2;14235 -2;12267 -1;14476 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02384 B13824.184;04680 B13824.201;06948 B13824.202;06948 B13824.203;09445 B13824.204;06961 B13824.205;09450 B13824.206;09450 B13824.207;12267 B13824.208;12469 B13824.186;13307 B13824.188;13307 B13824.190;14229 B13824.192;13314 B13824.194;14235 B13824.196;14235 B13824.198;14476 B13824.200"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-28855) 8388608, degreeTerms% "02373 1;02379 -1;05936 -1;13080 -1;06948 -1;13307 -1;09009 -1;13953 -1;09445 -1;14229 -1;09015 -1;13959 -1;09450 -1;14235 -1;12187 -1;14384 -1;12267 -1;14476 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02379 B13824.287;05936 B13824.288;06948 B13824.202;09009 B13824.211;09445 B13824.204;09015 B13824.212;09450 B13824.206;12187 B13824.213;12267 B13824.208;13080 B13824.285;13307 B13824.188;13953 B13824.191;14229 B13824.192;13959 B13824.195;14235 B13824.196;14384 B13824.199;14476 B13824.200"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-28855) 8388608, degreeTerms% "02373 1;02379 -1;05936 -1;13080 -1;06948 -1;13307 -1;09009 -1;13953 -1;09445 -1;14229 -1;09015 -1;13959 -1;09450 -1;14235 -1;12187 -1;14384 -1;12267 -1;14476 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1212135) 67108864, degreeTerms% "02373 1;02376 -1;05959 -1;13122 -1;06961 -1;13314 -1;09015 -2;13959 -2;09450 -2;14235 -2;12187 -1;14384 -1;12267 -1;14476 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02376 B13824.184;05959 B13824.289;06961 B13824.205;09015 B13824.212;09450 B13824.206;09015 B13824.281;09450 B13824.207;12187 B13824.213;12267 B13824.208;13122 B13824.193;13314 B13824.194;13959 B13824.195;14235 B13824.196;13959 B13824.197;14235 B13824.198;14384 B13824.199;14476 B13824.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (197041) 16777216, degreeTerms% "11959 1;11964 -1;21561 -1;23222 -1;23245 -2;30897 -2;30978 -1;37879 -1;23248 -1;30899 -1;30980 -2;37881 -2;38013 -1;43664 -1;43739 -1;43823 -1;43845 -2;43901 -2;43952 -1;44013 -1;43847 -1;43902 -1;43953 -2;44014 -2;44074 -1;44138 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11964 B13824.214;21561 B13824.215;23222 B13824.216;23245 B13824.217;30897 B13824.218;23245 B13824.219;30897 B13824.220;30978 B13824.221;37879 B13824.222;23248 B13824.223;30899 B13824.224;30980 B13824.225;37881 B13824.226;30980 B13824.227;37881 B13824.228;38013 B13824.229;43664 B13824.230;43739 B13824.231;43823 B13824.232;43845 B13824.233;43901 B13824.234;43845 B13824.235;43901 B13824.236;43952 B13824.237;44013 B13824.238;43847 B13824.239;43902 B13824.240;43953 B13824.241;44014 B13824.242;43953 B13824.243;44014 B13824.244;44074 B13824.245;44138 B13824.246"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-101719) 8388608, degreeTerms% "11959 1;11963 -1;21671 -1;23222 -1;25097 -2;30897 -2;34760 -1;37879 -1;25100 -1;30899 -1;34761 -2;37881 -2;43647 -1;43664 -1;23584 -1;43823 -1;32447 -2;43901 -2;38640 -1;44013 -1;32449 -1;43902 -1;38642 -2;44014 -2;44101 -1;44138 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11963 B13824.214;21671 B13824.247;23222 B13824.216;25097 B13824.248;30897 B13824.218;25097 B13824.249;30897 B13824.220;34760 B13824.250;37879 B13824.222;25100 B13824.251;30899 B13824.224;34761 B13824.252;37881 B13824.226;34761 B13824.253;37881 B13824.228;43647 B13824.254;43664 B13824.230;23584 B13824.255;43823 B13824.232;32447 B13824.256;43901 B13824.234;32447 B13824.257;43901 B13824.236;38640 B13824.258;44013 B13824.238;32449 B13824.259;43902 B13824.240;38642 B13824.260;44014 B13824.242;38642 B13824.261;44014 B13824.244;44101 B13824.262;44138 B13824.246"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3449) 2097152, degreeTerms% "11959 1;11962 -1;21968 -1;23245 -1;25097 -1;30897 -1;28105 -1;30978 -1;34760 -1;37879 -1;28121 -1;30980 -1;34761 -1;37881 -1;37854 -1;38013 -1;43647 -1;43664 -1;31644 -1;43845 -1;32447 -1;43901 -1;38374 -1;43952 -1;38640 -1;44013 -1;38376 -1;43953 -1;38642 -1;44014 -1;44045 -1;44074 -1;44101 -1;44138 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11962 B13824.290;21968 B13824.264;23245 B13824.217;25097 B13824.248;30897 B13824.218;28105 B13824.265;30978 B13824.221;34760 B13824.250;37879 B13824.222;28121 B13824.266;30980 B13824.225;34761 B13824.252;37881 B13824.226;37854 B13824.267;38013 B13824.229;43647 B13824.254;43664 B13824.230;31644 B13824.276;43845 B13824.233;32447 B13824.256;43901 B13824.234;38374 B13824.269;43952 B13824.237;38640 B13824.258;44013 B13824.238;38376 B13824.270;43953 B13824.241;38642 B13824.260;44014 B13824.242;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (3449) 2097152, degreeTerms% "11959 1;11962 -1;21968 -1;23245 -1;25097 -1;30897 -1;28105 -1;30978 -1;34760 -1;37879 -1;28121 -1;30980 -1;34761 -1;37881 -1;37854 -1;38013 -1;43647 -1;43664 -1;31644 -1;43845 -1;32447 -1;43901 -1;38374 -1;43952 -1;38640 -1;44013 -1;38376 -1;43953 -1;38642 -1;44014 -1;44045 -1;44074 -1;44101 -1;44138 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-122555) 16777216, degreeTerms% "11959 1;11961 -1;21981 -1;23248 -1;25100 -1;30899 -1;28121 -2;30980 -2;34761 -2;37881 -2;37854 -1;38013 -1;43647 -1;43664 -1;31648 -1;43847 -1;32449 -1;43902 -1;38376 -2;43953 -2;38642 -2;44014 -2;44045 -1;44074 -1;44101 -1;44138 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11961 B13824.214;21981 B13824.291;23248 B13824.223;25100 B13824.251;30899 B13824.224;28121 B13824.266;30980 B13824.225;34761 B13824.252;37881 B13824.226;28121 B13824.284;30980 B13824.227;34761 B13824.253;37881 B13824.228;37854 B13824.267;38013 B13824.229;43647 B13824.254;43664 B13824.230;31648 B13824.274;43847 B13824.239;32449 B13824.259;43902 B13824.240;38376 B13824.270;43953 B13824.241;38642 B13824.260;44014 B13824.242;38376 B13824.275;43953 B13824.243;38642 B13824.261;44014 B13824.244;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (71945) 67108864, degreeTerms% "11959 1;11960 -1;23214 -1;43739 -1;23584 -1;43823 -1;31644 -2;43845 -2;32447 -2;43901 -2;38374 -1;43952 -1;38640 -1;44013 -1;31648 -1;43847 -1;32449 -1;43902 -1;38376 -2;43953 -2;38642 -2;44014 -2;44045 -1;44074 -1;44101 -1;44138 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11960 B13824.214;23214 B13824.272;43739 B13824.231;23584 B13824.255;43823 B13824.232;31644 B13824.276;43845 B13824.233;32447 B13824.256;43901 B13824.234;31644 B13824.277;43845 B13824.235;32447 B13824.257;43901 B13824.236;38374 B13824.269;43952 B13824.237;38640 B13824.258;44013 B13824.238;31648 B13824.274;43847 B13824.239;32449 B13824.259;43902 B13824.240;38376 B13824.270;43953 B13824.241;38642 B13824.260;44014 B13824.242;38376 B13824.275;43953 B13824.243;38642 B13824.261;44014 B13824.244;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3092697) 67108864, degreeTerms% "11965 1;11969 -1;21562 -1;23228 -1;23256 -3;30908 -3;30990 -3;37890 -3;38016 -1;43665 -1;43730 -1;43824 -1;43848 -3;43903 -3;43954 -3;44015 -3;44075 -1;44139 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11969 B13824.214;21562 B13824.215;23228 B13824.216;23256 B13824.217;30908 B13824.218;23256 B13824.219;30908 B13824.220;30990 B13824.221;37890 B13824.222;23256 B13824.223;30908 B13824.224;30990 B13824.225;37890 B13824.226;30990 B13824.227;37890 B13824.228;38016 B13824.229;43665 B13824.230;43730 B13824.231;43824 B13824.232;43848 B13824.233;43903 B13824.234;43848 B13824.235;43903 B13824.236;43954 B13824.237;44015 B13824.238;43848 B13824.239;43903 B13824.240;43954 B13824.241;44015 B13824.242;43954 B13824.243;44015 B13824.244;44075 B13824.245;44139 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-422017) 8388608, degreeTerms% "11965 1;11968 -1;21681 -1;23228 -1;25122 -3;30908 -3;34777 -3;37890 -3;43648 -1;43665 -1;23585 -1;43824 -1;32455 -3;43903 -3;38648 -3;44015 -3;44102 -1;44139 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11968 B13824.214;21681 B13824.247;23228 B13824.216;25122 B13824.248;30908 B13824.218;25122 B13824.249;30908 B13824.220;34777 B13824.250;37890 B13824.222;25122 B13824.251;30908 B13824.224;34777 B13824.252;37890 B13824.226;34777 B13824.253;37890 B13824.228;43648 B13824.254;43665 B13824.230;23585 B13824.255;43824 B13824.232;32455 B13824.256;43903 B13824.234;32455 B13824.257;43903 B13824.236;38648 B13824.258;44015 B13824.238;32455 B13824.259;43903 B13824.240;38648 B13824.260;44015 B13824.242;38648 B13824.261;44015 B13824.244;44102 B13824.292;44139 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;11967 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;38016 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;44015 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11967 B13824.263;21982 B13824.264;23256 B13824.217;25122 B13824.248;30908 B13824.218;28132 B13824.265;30990 B13824.221;34777 B13824.250;37890 B13824.222;28132 B13824.266;30990 B13824.225;34777 B13824.252;37890 B13824.226;37857 B13824.267;38016 B13824.229;43648 B13824.254;43665 B13824.230;31627 B13824.276;43848 B13824.233;32455 B13824.256;43903 B13824.234;38382 B13824.269;43954 B13824.237;38648 B13824.258;44015 B13824.238;38382 B13824.270;43954 B13824.241;38648 B13824.260;44015 B13824.242;44046 B13824.293;44075 B13824.245;44102 B13824.292;44139 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;11967 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;38016 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;44015 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;11967 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;38016 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;44015 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1004237) 67108864, degreeTerms% "11965 1;11966 -1;23199 -1;43730 -1;23585 -1;43824 -1;31627 -3;43848 -3;32455 -3;43903 -3;38382 -3;43954 -3;38648 -3;44015 -3;44046 -1;44075 -1;44102 -1;44139 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11966 B13824.214;23199 B13824.272;43730 B13824.231;23585 B13824.255;43824 B13824.232;31627 B13824.276;43848 B13824.233;32455 B13824.256;43903 B13824.234;31627 B13824.277;43848 B13824.235;32455 B13824.257;43903 B13824.236;38382 B13824.269;43954 B13824.237;38648 B13824.258;44015 B13824.238;31627 B13824.278;43848 B13824.239;32455 B13824.259;43903 B13824.240;38382 B13824.270;43954 B13824.241;38648 B13824.260;44015 B13824.242;38382 B13824.275;43954 B13824.243;38648 B13824.261;44015 B13824.244;44046 B13824.293;44075 B13824.245;44102 B13824.292;44139 B13824.246"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (212909) 33554432, degreeTerms% "11970 1;11975 -1;21564 -1;23229 -1;23257 -1;30909 -1;23260 -2;30910 -2;30992 -2;37891 -2;30995 -1;37893 -1;38018 -1;43667 -1;43734 -1;43826 -1;43850 -1;43904 -1;43852 -2;43905 -2;43955 -2;44016 -2;43956 -1;44017 -1;44076 -1;44140 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11975 B13824.214;21564 B13824.215;23229 B13824.216;23257 B13824.217;30909 B13824.218;23260 B13824.219;30910 B13824.220;30992 B13824.221;37891 B13824.222;23260 B13824.223;30910 B13824.224;30992 B13824.225;37891 B13824.226;30995 B13824.227;37893 B13824.228;38018 B13824.229;43667 B13824.230;43734 B13824.231;43826 B13824.232;43850 B13824.233;43904 B13824.234;43852 B13824.235;43905 B13824.236;43955 B13824.237;44016 B13824.238;43852 B13824.239;43905 B13824.240;43955 B13824.241;44016 B13824.242;43956 B13824.243;44017 B13824.244;44076 B13824.245;44140 B13824.246"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (6845) 2097152, degreeTerms% "11970 1;11974 -1;21675 -1;23229 -1;25092 -1;30909 -1;25107 -2;30910 -2;34757 -2;37891 -2;34768 -1;37893 -1;43649 -1;43667 -1;23577 -1;43826 -1;32423 -1;43904 -1;32432 -2;43905 -2;38616 -2;44016 -2;38633 -1;44017 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11974 B13824.214;21675 B13824.247;23229 B13824.216;25092 B13824.248;30909 B13824.218;25107 B13824.249;30910 B13824.220;34757 B13824.250;37891 B13824.222;25107 B13824.251;30910 B13824.224;34757 B13824.252;37891 B13824.226;34768 B13824.253;37893 B13824.228;43649 B13824.254;43667 B13824.230;23577 B13824.255;43826 B13824.232;32423 B13824.256;43904 B13824.234;32432 B13824.257;43905 B13824.236;38616 B13824.258;44016 B13824.238;32432 B13824.259;43905 B13824.240;38616 B13824.260;44016 B13824.242;38633 B13824.261;44017 B13824.244;44093 B13824.262;44140 B13824.246"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1731947) 67108864, degreeTerms% "11970 1;11973 -1;21962 -1;23257 -1;25092 -1;30909 -1;28115 -2;30992 -2;34757 -2;37891 -2;37859 -1;38018 -1;43649 -1;43667 -1;31629 -1;43850 -1;32423 -1;43904 -1;38358 -2;43955 -2;38616 -2;44016 -2;44037 -1;44076 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11973 B13824.214;21962 B13824.264;23257 B13824.217;25092 B13824.248;30909 B13824.218;28115 B13824.265;30992 B13824.221;34757 B13824.250;37891 B13824.222;28115 B13824.266;30992 B13824.225;34757 B13824.252;37891 B13824.226;37859 B13824.267;38018 B13824.229;43649 B13824.254;43667 B13824.230;31629 B13824.276;43850 B13824.233;32423 B13824.256;43904 B13824.234;38358 B13824.269;43955 B13824.237;38616 B13824.258;44016 B13824.238;38358 B13824.270;43955 B13824.241;38616 B13824.260;44016 B13824.242;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (271933) 67108864, degreeTerms% "11970 1;11972 -1;21983 -1;23260 -1;25107 -1;30910 -1;28115 -1;30992 -1;34757 -1;37891 -1;28133 -1;30995 -1;34768 -1;37893 -1;37859 -1;38018 -1;43649 -1;43667 -1;31632 -1;43852 -1;32432 -1;43905 -1;38358 -1;43955 -1;38616 -1;44016 -1;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;44076 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11972 B13824.282;21983 B13824.283;23260 B13824.219;25107 B13824.249;30910 B13824.220;28115 B13824.265;30992 B13824.221;34757 B13824.250;37891 B13824.222;28133 B13824.284;30995 B13824.227;34768 B13824.253;37893 B13824.228;37859 B13824.267;38018 B13824.229;43649 B13824.254;43667 B13824.230;31632 B13824.277;43852 B13824.235;32432 B13824.257;43905 B13824.236;38358 B13824.269;43955 B13824.237;38616 B13824.258;44016 B13824.238;38367 B13824.275;43956 B13824.243;38633 B13824.261;44017 B13824.244;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (271933) 67108864, degreeTerms% "11970 1;11972 -1;21983 -1;23260 -1;25107 -1;30910 -1;28115 -1;30992 -1;34757 -1;37891 -1;28133 -1;30995 -1;34768 -1;37893 -1;37859 -1;38018 -1;43649 -1;43667 -1;31632 -1;43852 -1;32432 -1;43905 -1;38358 -1;43955 -1;38616 -1;44016 -1;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;44076 -1;44093 -1;44140 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3128179) 33554432, degreeTerms% "11970 1;11971 -1;23201 -1;43734 -1;23577 -1;43826 -1;31629 -1;43850 -1;32423 -1;43904 -1;31632 -2;43852 -2;32432 -2;43905 -2;38358 -2;43955 -2;38616 -2;44016 -2;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;44076 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11971 B13824.214;23201 B13824.272;43734 B13824.231;23577 B13824.255;43826 B13824.232;31629 B13824.276;43850 B13824.233;32423 B13824.256;43904 B13824.234;31632 B13824.277;43852 B13824.235;32432 B13824.257;43905 B13824.236;38358 B13824.269;43955 B13824.237;38616 B13824.258;44016 B13824.238;31632 B13824.278;43852 B13824.239;32432 B13824.259;43905 B13824.240;38358 B13824.270;43955 B13824.241;38616 B13824.260;44016 B13824.242;38367 B13824.275;43956 B13824.243;38633 B13824.261;44017 B13824.244;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2063629) 67108864, degreeTerms% "11976 1;11981 -1;21565 -1;23231 -1;23258 -2;30912 -2;30991 -1;37894 -1;23261 -1;30914 -1;30993 -2;37896 -2;38017 -1;43668 -1;43735 -1;43827 -1;43851 -2;43906 -2;43957 -1;44018 -1;43853 -1;43907 -1;43958 -2;44019 -2;44077 -1;44141 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11981 B13824.214;21565 B13824.215;23231 B13824.216;23258 B13824.217;30912 B13824.218;23258 B13824.219;30912 B13824.220;30991 B13824.221;37894 B13824.222;23261 B13824.223;30914 B13824.224;30993 B13824.225;37896 B13824.226;30993 B13824.227;37896 B13824.228;38017 B13824.229;43668 B13824.230;43735 B13824.231;43827 B13824.232;43851 B13824.233;43906 B13824.234;43851 B13824.235;43906 B13824.236;43957 B13824.237;44018 B13824.238;43853 B13824.239;43907 B13824.240;43958 B13824.241;44019 B13824.242;43958 B13824.243;44019 B13824.244;44077 B13824.245;44141 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-39747) 33554432, degreeTerms% "11976 1;11980 -1;21682 -1;23231 -1;25117 -2;30912 -2;34771 -1;37894 -1;25123 -1;30914 -1;34776 -2;37896 -2;43650 -1;43668 -1;23587 -1;43827 -1;32456 -2;43906 -2;38649 -1;44018 -1;32458 -1;43907 -1;38651 -2;44019 -2;44103 -1;44141 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11980 B13824.214;21682 B13824.247;23231 B13824.216;25117 B13824.248;30912 B13824.218;25117 B13824.249;30912 B13824.220;34771 B13824.250;37894 B13824.222;25123 B13824.251;30914 B13824.224;34776 B13824.252;37896 B13824.226;34776 B13824.253;37896 B13824.228;43650 B13824.254;43668 B13824.230;23587 B13824.255;43827 B13824.232;32456 B13824.256;43906 B13824.234;32456 B13824.257;43906 B13824.236;38649 B13824.258;44018 B13824.238;32458 B13824.259;43907 B13824.240;38651 B13824.260;44019 B13824.242;38651 B13824.261;44019 B13824.244;44103 B13824.292;44141 B13824.246"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-25801) 33554432, degreeTerms% "11976 1;11979 -1;21969 -1;23258 -1;25117 -1;30912 -1;28106 -1;30991 -1;34771 -1;37894 -1;28122 -1;30993 -1;34776 -1;37896 -1;37858 -1;38017 -1;43650 -1;43668 -1;31630 -1;43851 -1;32456 -1;43906 -1;38383 -1;43957 -1;38649 -1;44018 -1;38385 -1;43958 -1;38651 -1;44019 -1;44047 -1;44077 -1;44103 -1;44141 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11979 B13824.290;21969 B13824.264;23258 B13824.217;25117 B13824.248;30912 B13824.218;28106 B13824.265;30991 B13824.221;34771 B13824.250;37894 B13824.222;28122 B13824.266;30993 B13824.225;34776 B13824.252;37896 B13824.226;37858 B13824.267;38017 B13824.229;43650 B13824.254;43668 B13824.230;31630 B13824.276;43851 B13824.233;32456 B13824.256;43906 B13824.234;38383 B13824.269;43957 B13824.237;38649 B13824.258;44018 B13824.238;38385 B13824.270;43958 B13824.241;38651 B13824.260;44019 B13824.242;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-25801) 33554432, degreeTerms% "11976 1;11979 -1;21969 -1;23258 -1;25117 -1;30912 -1;28106 -1;30991 -1;34771 -1;37894 -1;28122 -1;30993 -1;34776 -1;37896 -1;37858 -1;38017 -1;43650 -1;43668 -1;31630 -1;43851 -1;32456 -1;43906 -1;38383 -1;43957 -1;38649 -1;44018 -1;38385 -1;43958 -1;38651 -1;44019 -1;44047 -1;44077 -1;44103 -1;44141 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (31543) 16777216, degreeTerms% "11976 1;11978 -1;21984 -1;23261 -1;25123 -1;30914 -1;28122 -2;30993 -2;34776 -2;37896 -2;37858 -1;38017 -1;43650 -1;43668 -1;31634 -1;43853 -1;32458 -1;43907 -1;38385 -2;43958 -2;38651 -2;44019 -2;44047 -1;44077 -1;44103 -1;44141 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11978 B13824.214;21984 B13824.291;23261 B13824.223;25123 B13824.251;30914 B13824.224;28122 B13824.266;30993 B13824.225;34776 B13824.252;37896 B13824.226;28122 B13824.284;30993 B13824.227;34776 B13824.253;37896 B13824.228;37858 B13824.267;38017 B13824.229;43650 B13824.254;43668 B13824.230;31634 B13824.278;43853 B13824.239;32458 B13824.259;43907 B13824.240;38385 B13824.270;43958 B13824.241;38651 B13824.260;44019 B13824.242;38385 B13824.275;43958 B13824.243;38651 B13824.261;44019 B13824.244;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (138107) 33554432, degreeTerms% "11976 1;11977 -1;23203 -1;43735 -1;23587 -1;43827 -1;31630 -2;43851 -2;32456 -2;43906 -2;38383 -1;43957 -1;38649 -1;44018 -1;31634 -1;43853 -1;32458 -1;43907 -1;38385 -2;43958 -2;38651 -2;44019 -2;44047 -1;44077 -1;44103 -1;44141 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11977 B13824.214;23203 B13824.272;43735 B13824.231;23587 B13824.255;43827 B13824.232;31630 B13824.276;43851 B13824.233;32456 B13824.256;43906 B13824.234;31630 B13824.277;43851 B13824.235;32456 B13824.257;43906 B13824.236;38383 B13824.269;43957 B13824.237;38649 B13824.258;44018 B13824.238;31634 B13824.278;43853 B13824.239;32458 B13824.259;43907 B13824.240;38385 B13824.270;43958 B13824.241;38651 B13824.260;44019 B13824.242;38385 B13824.275;43958 B13824.243;38651 B13824.261;44019 B13824.244;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows13984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-539465) 8388608, degreeTerms% "00683 1;00687 -1;02287 -1;03281 -1;03350 -2;03648 -2;03713 -1;03763 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00687 B13824.294;02287 B13824.295;03281 B13824.296;03350 B13824.297;03648 B13824.298;03350 B13824.299;03648 B13824.300;03713 B13824.301;03763 B13824.302"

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
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1978923) 67108864, degreeTerms% "00683 1;00690 -1;02283 -1;03281 -1;03341 -2;03648 -2;03705 -1;03763 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00690 B13824.294;02283 B13824.184;03281 B13824.296;03341 B13824.303;03648 B13824.298;03341 B13824.304;03648 B13824.300;03705 B13824.305;03763 B13824.302"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-298517) 16777216, degreeTerms% "00683 1;00684 -1;02394 -1;03350 -1;03341 -1;03648 -1;03511 -1;03713 -1;03705 -1;03763 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00684 B13824.306;02394 B13824.307;03341 B13824.303;03350 B13824.297;03648 B13824.298;03511 B13824.308;03705 B13824.305;03713 B13824.301;03763 B13824.302"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-298517) 16777216, degreeTerms% "00683 1;00684 -1;02394 -1;03350 -1;03341 -1;03648 -1;03511 -1;03713 -1;03705 -1;03763 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2241757) 67108864, degreeTerms% "02277 1;02278 -1;11987 -1;12472 -1;13031 -1;13190 -1;13056 -2;13234 -2;13827 -2;14103 -2;13896 -1;14172 -1;14328 -1;14420 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02278 B13824.184;11987 B13824.185;12472 B13824.309;13031 B13824.187;13190 B13824.188;13056 B13824.189;13234 B13824.190;13827 B13824.191;14103 B13824.192;13056 B13824.193;13234 B13824.194;13827 B13824.195;14103 B13824.196;13896 B13824.197;14172 B13824.198;14328 B13824.199;14420 B13824.200"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-883685) 67108864, degreeTerms% "02277 1;02288 -1;04643 -1;12472 -1;06812 -1;13190 -1;06856 -2;13234 -2;09359 -2;14103 -2;09403 -1;14172 -1;12236 -1;14420 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02288 B13824.184;04643 B13824.310;06812 B13824.202;06856 B13824.203;09359 B13824.204;06856 B13824.205;09359 B13824.206;09403 B13824.207;12236 B13824.208;12472 B13824.309;13190 B13824.188;13234 B13824.190;14103 B13824.192;13234 B13824.194;14103 B13824.196;14172 B13824.198;14420 B13824.200"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (26213) 67108864, degreeTerms% "02277 1;02284 -1;05885 -1;13031 -1;06812 -1;13190 -1;08909 -2;13827 -2;09359 -2;14103 -2;12138 -1;14328 -1;12236 -1;14420 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02284 B13824.184;05885 B13824.210;06812 B13824.202;08909 B13824.211;09359 B13824.204;08909 B13824.212;09359 B13824.206;12138 B13824.213;12236 B13824.208;13031 B13824.187;13190 B13824.188;13827 B13824.191;14103 B13824.192;13827 B13824.195;14103 B13824.196;14328 B13824.199;14420 B13824.200"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (105969) 67108864, degreeTerms% "02277 1;02280 -1;05906 -1;13056 -1;06856 -1;13234 -1;08909 -1;13827 -1;09359 -1;14103 -1;08971 -1;13896 -1;09403 -1;14172 -1;12138 -1;14328 -1;12236 -1;14420 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02280 B13824.279;05906 B13824.280;06856 B13824.203;08909 B13824.211;09359 B13824.204;08971 B13824.281;09403 B13824.207;12138 B13824.213;12236 B13824.208;13056 B13824.189;13234 B13824.190;13827 B13824.191;14103 B13824.192;13896 B13824.197;14172 B13824.198;14328 B13824.199;14420 B13824.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (105969) 67108864, degreeTerms% "02277 1;02280 -1;05906 -1;13056 -1;06856 -1;13234 -1;08909 -1;13827 -1;09359 -1;14103 -1;08971 -1;13896 -1;09403 -1;14172 -1;12138 -1;14328 -1;12236 -1;14420 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4361113) 67108864, degreeTerms% "11982 1;11987 -1;21566 -1;23232 -1;23262 -1;30915 -1;23276 -2;30921 -2;31001 -2;37897 -2;31016 -1;37911 -1;38023 -1;43672 -1;43743 -1;43828 -1;43854 -1;43908 -1;43857 -2;43912 -2;43959 -2;44020 -2;43965 -1;44026 -1;44078 -1;44142 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11987 B13824.214;21566 B13824.215;23232 B13824.216;23262 B13824.217;30915 B13824.218;23276 B13824.219;30921 B13824.220;31001 B13824.221;37897 B13824.222;23276 B13824.223;30921 B13824.224;31001 B13824.225;37897 B13824.226;31016 B13824.227;37911 B13824.228;38023 B13824.229;43672 B13824.230;43743 B13824.231;43828 B13824.232;43854 B13824.233;43908 B13824.234;43857 B13824.311;43912 B13824.236;43959 B13824.237;44020 B13824.238;43857 B13824.312;43912 B13824.240;43959 B13824.241;44020 B13824.242;43965 B13824.243;44026 B13824.244;44078 B13824.245;44142 B13824.246"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (339591) 33554432, degreeTerms% "11982 1;11986 -1;21672 -1;23232 -1;25086 -1;30915 -1;25101 -2;30921 -2;34750 -2;37897 -2;34763 -1;37911 -1;43651 -1;43672 -1;23574 -1;43828 -1;32418 -1;43908 -1;32427 -2;43912 -2;38610 -2;44020 -2;38630 -1;44026 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11986 B13824.214;21672 B13824.247;23232 B13824.216;25086 B13824.248;30915 B13824.218;25101 B13824.249;30921 B13824.220;34750 B13824.250;37897 B13824.222;25101 B13824.251;30921 B13824.224;34750 B13824.252;37897 B13824.226;34763 B13824.253;37911 B13824.228;43651 B13824.254;43672 B13824.230;23574 B13824.255;43828 B13824.232;32418 B13824.256;43908 B13824.234;32427 B13824.257;43912 B13824.236;38610 B13824.258;44020 B13824.238;32427 B13824.259;43912 B13824.240;38610 B13824.260;44020 B13824.242;38630 B13824.261;44026 B13824.244;44089 B13824.262;44142 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-338997) 67108864, degreeTerms% "11982 1;11985 -1;21958 -1;23262 -1;25086 -1;30915 -1;28108 -2;31001 -2;34750 -2;37897 -2;37867 -1;38023 -1;43651 -1;43672 -1;31635 -1;43854 -1;32418 -1;43908 -1;38353 -2;43959 -2;38610 -2;44020 -2;44033 -1;44078 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11985 B13824.214;21958 B13824.264;23262 B13824.217;25086 B13824.248;30915 B13824.218;28108 B13824.265;31001 B13824.221;34750 B13824.250;37897 B13824.222;28108 B13824.266;31001 B13824.225;34750 B13824.252;37897 B13824.226;37867 B13824.267;38023 B13824.229;43651 B13824.254;43672 B13824.230;31635 B13824.268;43854 B13824.233;32418 B13824.256;43908 B13824.234;38353 B13824.269;43959 B13824.237;38610 B13824.258;44020 B13824.238;38353 B13824.270;43959 B13824.241;38610 B13824.260;44020 B13824.242;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (33077) 16777216, degreeTerms% "11982 1;11984 -1;21985 -1;23276 -1;25101 -1;30921 -1;28108 -1;31001 -1;34750 -1;37897 -1;28134 -1;31016 -1;34763 -1;37911 -1;37867 -1;38023 -1;43651 -1;43672 -1;31639 -1;43857 -1;32427 -1;43912 -1;38353 -1;43959 -1;38610 -1;44020 -1;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;44078 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11984 B13824.282;21985 B13824.283;23276 B13824.219;25101 B13824.249;30921 B13824.220;28108 B13824.265;31001 B13824.221;34750 B13824.250;37897 B13824.222;28134 B13824.284;31016 B13824.227;34763 B13824.253;37911 B13824.228;37867 B13824.267;38023 B13824.229;43651 B13824.254;43672 B13824.230;31639 B13824.273;43857 B13824.311;32427 B13824.257;43912 B13824.236;38353 B13824.269;43959 B13824.237;38610 B13824.258;44020 B13824.238;38364 B13824.275;43965 B13824.243;38630 B13824.261;44026 B13824.244;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (33077) 16777216, degreeTerms% "11982 1;11984 -1;21985 -1;23276 -1;25101 -1;30921 -1;28108 -1;31001 -1;34750 -1;37897 -1;28134 -1;31016 -1;34763 -1;37911 -1;37867 -1;38023 -1;43651 -1;43672 -1;31639 -1;43857 -1;32427 -1;43912 -1;38353 -1;43959 -1;38610 -1;44020 -1;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;44078 -1;44089 -1;44142 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-284795) 4194304, degreeTerms% "11982 1;11983 -1;23208 -1;43743 -1;23574 -1;43828 -1;31635 -1;43854 -1;32418 -1;43908 -1;31639 -2;43857 -2;32427 -2;43912 -2;38353 -2;43959 -2;38610 -2;44020 -2;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;44078 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11983 B13824.214;23208 B13824.272;43743 B13824.231;23574 B13824.255;43828 B13824.232;31635 B13824.268;43854 B13824.233;32418 B13824.256;43908 B13824.234;31639 B13824.273;43857 B13824.311;32427 B13824.257;43912 B13824.236;38353 B13824.269;43959 B13824.237;38610 B13824.258;44020 B13824.238;31639 B13824.274;43857 B13824.312;32427 B13824.259;43912 B13824.240;38353 B13824.270;43959 B13824.241;38610 B13824.260;44020 B13824.242;38364 B13824.275;43965 B13824.243;38630 B13824.261;44026 B13824.244;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1035257) 16777216, degreeTerms% "00706 1;00713 -1;02303 -1;03301 -2;03661 -1;03367 -1;03680 -2;03775 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00713 B13824.294;02303 B13824.184;03301 B13824.296;03301 B13824.303;03661 B13824.298;03367 B13824.304;03680 B13824.300;03680 B13824.305;03775 B13824.302"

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

end EN.Certificate.ReplayDegreeRows.Rows14000
end
