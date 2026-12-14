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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P059
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P067
public import ENReplay.Keys.P069
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2816263) 67108864, degreeTerms% "03689 1;03694 -1;09422 -1;14093 -1;11663 -2;15322 -2;11920 -1;15725 -1;14198 -1;15563 -1;15332 -2;15859 -2;15729 -1;15907 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03694 B14208.142;09422 B14208.241;11663 B14208.161;11663 B14208.169;11920 B14208.162;14093 B14208.147;15322 B14208.245;15322 B14208.149;15725 B14208.150;14198 B14208.173;15332 B14208.247;15332 B14208.171;15729 B14208.166;15563 B14208.155;15859 B14208.246;15859 B14208.157;15907 B14208.158"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1467) 16777216, degreeTerms% "03689 1;03698 -1;09398 -1;14141 -1;11663 -1;15322 -1;11633 -1;15280 -1;11920 -1;15725 -1;14166 -1;15594 -1;15332 -1;15859 -1;15283 -1;15830 -1;15729 -1;15907 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03698 B14208.240;09398 B14208.159;11633 B14208.160;11663 B14208.161;11920 B14208.162;14141 B14208.144;15280 B14208.250;15322 B14208.245;15725 B14208.150;14166 B14208.163;15283 B14208.253;15332 B14208.247;15729 B14208.166;15594 B14208.152;15830 B14208.252;15859 B14208.246;15907 B14208.158"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1467) 16777216, degreeTerms% "03689 1;03698 -1;09398 -1;14141 -1;11663 -1;15322 -1;11633 -1;15280 -1;11920 -1;15725 -1;14166 -1;15594 -1;15332 -1;15859 -1;15283 -1;15830 -1;15729 -1;15907 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-460725) 67108864, degreeTerms% "03689 1;03690 -1;12219 -1;14373 -1;14198 -1;15563 -1;14166 -2;15594 -2;15332 -2;15859 -2;15283 -1;15830 -1;15729 -1;15907 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03690 B14208.142;12219 B14208.172;14166 B14208.163;14166 B14208.170;15283 B14208.253;14198 B14208.173;15332 B14208.247;15332 B14208.171;15729 B14208.166;14373 B14208.251;15594 B14208.152;15594 B14208.153;15830 B14208.252;15563 B14208.155;15859 B14208.246;15859 B14208.157;15907 B14208.158"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2141) 16777216, degreeTerms% "12168 1;12173 -1;21598 -1;23377 -1;23384 -2;31104 -2;31111 -1;37986 -1;23429 -1;31194 -1;31201 -2;38073 -2;38078 -1;43708 -1;43787 -1;43989 -1;43997 -2;44249 -2;44256 -1;44586 -1;44065 -1;44420 -1;44429 -2;44654 -2;44660 -1;44752 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12173 B14208.174;21598 B14208.175;23377 B14208.176;23384 B14208.177;31104 B14208.178;23384 B14208.179;31104 B14208.180;31111 B14208.181;37986 B14208.182;23429 B14208.183;31194 B14208.184;31201 B14208.185;38073 B14208.186;31201 B14208.187;38073 B14208.188;38078 B14208.189;43708 B14208.190;43787 B14208.191;43989 B14208.192;43997 B14208.193;44249 B14208.194;43997 B14208.195;44249 B14208.196;44256 B14208.197;44586 B14208.198;44065 B14208.199;44420 B14208.200;44429 B14208.201;44654 B14208.202;44429 B14208.203;44654 B14208.204;44660 B14208.205;44752 B14208.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-219745) 33554432, degreeTerms% "12168 1;12172 -1;22618 -1;23377 -1;28970 -2;31104 -2;35867 -1;37986 -1;30784 -1;31194 -1;37933 -2;38073 -2;43685 -1;43708 -1;38627 -1;43989 -1;41505 -2;44249 -2;42899 -1;44586 -1;44348 -1;44420 -1;44610 -2;44654 -2;44706 -1;44752 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12172 B14208.174;22618 B14208.207;23377 B14208.176;28970 B14208.208;31104 B14208.178;28970 B14208.209;31104 B14208.180;35867 B14208.254;37986 B14208.182;30784 B14208.211;31194 B14208.184;37933 B14208.212;38073 B14208.186;37933 B14208.213;38073 B14208.188;43685 B14208.214;43708 B14208.190;38627 B14208.215;43989 B14208.192;41505 B14208.255;44249 B14208.194;41505 B14208.256;44249 B14208.196;42899 B14208.257;44586 B14208.198;44348 B14208.219;44420 B14208.200;44610 B14208.220;44654 B14208.202;44610 B14208.221;44654 B14208.204;44706 B14208.222;44752 B14208.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (519311) 67108864, degreeTerms% "12168 1;12171 -1;22625 -1;23384 -1;28970 -1;31104 -1;28962 -1;31111 -1;35867 -1;37986 -1;30790 -1;31201 -1;37933 -1;38073 -1;37939 -1;38078 -1;43685 -1;43708 -1;38620 -1;43997 -1;41505 -1;44249 -1;41496 -1;44256 -1;42899 -1;44586 -1;44357 -1;44429 -1;44610 -1;44654 -1;44616 -1;44660 -1;44706 -1;44752 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12171 B14208.223;22625 B14208.258;23384 B14208.177;28970 B14208.208;31104 B14208.178;28962 B14208.225;31111 B14208.181;35867 B14208.254;37986 B14208.182;30790 B14208.226;31201 B14208.185;37933 B14208.212;38073 B14208.186;37939 B14208.227;38078 B14208.189;43685 B14208.214;43708 B14208.190;38620 B14208.259;43997 B14208.193;41505 B14208.255;44249 B14208.194;41496 B14208.229;44256 B14208.197;42899 B14208.257;44586 B14208.198;44357 B14208.230;44429 B14208.201;44610 B14208.220;44654 B14208.202;44616 B14208.231;44660 B14208.205;44706 B14208.222;44752 B14208.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (519311) 67108864, degreeTerms% "12168 1;12171 -1;22625 -1;23384 -1;28970 -1;31104 -1;28962 -1;31111 -1;35867 -1;37986 -1;30790 -1;31201 -1;37933 -1;38073 -1;37939 -1;38078 -1;43685 -1;43708 -1;38620 -1;43997 -1;41505 -1;44249 -1;41496 -1;44256 -1;42899 -1;44586 -1;44357 -1;44429 -1;44610 -1;44654 -1;44616 -1;44660 -1;44706 -1;44752 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (27617) 67108864, degreeTerms% "12168 1;12170 -1;23176 -1;23429 -1;30784 -1;31194 -1;30790 -2;31201 -2;37933 -2;38073 -2;37939 -1;38078 -1;43685 -1;43708 -1;44041 -1;44065 -1;44348 -1;44420 -1;44357 -2;44429 -2;44610 -2;44654 -2;44616 -1;44660 -1;44706 -1;44752 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12170 B14208.174;23176 B14208.232;23429 B14208.183;30784 B14208.211;31194 B14208.184;30790 B14208.226;31201 B14208.185;37933 B14208.212;38073 B14208.186;30790 B14208.233;31201 B14208.187;37933 B14208.213;38073 B14208.188;37939 B14208.227;38078 B14208.189;43685 B14208.214;43708 B14208.190;44041 B14208.234;44065 B14208.199;44348 B14208.219;44420 B14208.200;44357 B14208.230;44429 B14208.201;44610 B14208.220;44654 B14208.202;44357 B14208.235;44429 B14208.203;44610 B14208.221;44654 B14208.204;44616 B14208.231;44660 B14208.205;44706 B14208.222;44752 B14208.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-673881) 67108864, degreeTerms% "12168 1;12169 -1;37865 -1;43787 -1;38627 -1;43989 -1;38620 -2;43997 -2;41505 -2;44249 -2;41496 -1;44256 -1;42899 -1;44586 -1;44041 -1;44065 -1;44348 -1;44420 -1;44357 -2;44429 -2;44610 -2;44654 -2;44616 -1;44660 -1;44706 -1;44752 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12169 B14208.174;37865 B14208.260;43787 B14208.191;38627 B14208.215;43989 B14208.192;38620 B14208.259;43997 B14208.193;41505 B14208.255;44249 B14208.194;38620 B14208.261;43997 B14208.195;41505 B14208.256;44249 B14208.196;41496 B14208.229;44256 B14208.197;42899 B14208.257;44586 B14208.198;44041 B14208.234;44065 B14208.199;44348 B14208.219;44420 B14208.200;44357 B14208.230;44429 B14208.201;44610 B14208.220;44654 B14208.202;44357 B14208.235;44429 B14208.203;44610 B14208.221;44654 B14208.204;44616 B14208.231;44660 B14208.205;44706 B14208.222;44752 B14208.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-567725) 8388608, degreeTerms% "03747 1;03748 -1;12180 -1;14100 -1;14188 -1;15328 -1;14280 -1;15356 -1;15385 -1;15769 -1;14354 -1;15551 -1;15550 -1;15855 -1;15661 -1;15872 -1;15871 -1;15926 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03748 B14208.142;12180 B14208.262;14188 B14208.163;14100 B14208.170;15328 B14208.263;14280 B14208.264;15385 B14208.165;15356 B14208.242;15769 B14208.265;14354 B14208.151;15550 B14208.152;15551 B14208.266;15855 B14208.154;15661 B14208.155;15871 B14208.156;15872 B14208.267;15926 B14208.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-10358743) 67108864, degreeTerms% "03747 1;03754 -1;09435 -1;14100 -1;11708 -1;15328 -1;11728 -1;15356 -1;11940 -1;15769 -1;14185 -1;15551 -1;15326 -1;15855 -1;15383 -1;15872 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03754 B14208.142;09435 B14208.268;11708 B14208.160;11728 B14208.269;11940 B14208.162;14185 B14208.145;15326 B14208.146;15383 B14208.238;15767 B14208.150;14100 B14208.170;15328 B14208.263;15356 B14208.242;15769 B14208.265;15551 B14208.266;15855 B14208.154;15872 B14208.267;15926 B14208.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-188967) 33554432, degreeTerms% "03747 1;03755 -1;09434 -1;14188 -1;11708 -1;15328 -1;11727 -1;15385 -1;11940 -1;15769 -1;14097 -1;15550 -1;15326 -1;15855 -1;15354 -1;15871 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03755 B14208.270;09434 B14208.159;11708 B14208.160;11727 B14208.161;11940 B14208.162;14097 B14208.144;15326 B14208.146;15354 B14208.148;15767 B14208.150;14188 B14208.163;15328 B14208.263;15385 B14208.165;15769 B14208.265;15550 B14208.152;15855 B14208.154;15871 B14208.156;15926 B14208.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-370389) 67108864, degreeTerms% "03747 1;03751 -1;09489 -1;14280 -1;11728 -1;15356 -1;11727 -1;15385 -1;11940 -1;15769 -1;14277 -1;15661 -1;15383 -1;15872 -1;15354 -1;15871 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03751 B14208.142;09489 B14208.241;11727 B14208.161;11728 B14208.269;11940 B14208.162;14277 B14208.147;15354 B14208.148;15383 B14208.238;15767 B14208.150;14280 B14208.264;15385 B14208.165;15356 B14208.242;15769 B14208.265;15661 B14208.155;15871 B14208.156;15872 B14208.267;15926 B14208.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-137971) 33554432, degreeTerms% "03747 1;03749 -1;12176 -1;14354 -1;14185 -1;15551 -1;14097 -1;15550 -1;15326 -1;15855 -1;14277 -1;15661 -1;15383 -1;15872 -1;15354 -1;15871 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03749 B14208.142;12176 B14208.143;14097 B14208.144;14185 B14208.145;15326 B14208.146;14277 B14208.147;15354 B14208.148;15383 B14208.238;15767 B14208.150;14354 B14208.151;15550 B14208.152;15551 B14208.266;15855 B14208.154;15661 B14208.155;15871 B14208.156;15872 B14208.267;15926 B14208.158"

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

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-593985) 67108864, degreeTerms% "12174 1;12180 -1;21599 -1;23378 -1;23385 -1;31105 -1;23389 -1;31107 -1;31113 -1;37988 -1;23426 -1;31192 -1;31199 -1;38072 -1;31204 -1;38074 -1;38079 -1;43709 -1;43788 -1;43990 -1;43998 -1;44250 -1;44001 -1;44251 -1;44258 -1;44587 -1;44063 -1;44419 -1;44427 -1;44653 -1;44431 -1;44655 -1;44661 -1;44753 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12180 B14208.174;21599 B14208.175;23378 B14208.176;23385 B14208.177;31105 B14208.178;23389 B14208.179;31107 B14208.180;31113 B14208.181;37988 B14208.182;23426 B14208.183;31192 B14208.184;31199 B14208.185;38072 B14208.186;31204 B14208.187;38074 B14208.188;38079 B14208.189;43709 B14208.190;43788 B14208.191;43990 B14208.192;43998 B14208.193;44250 B14208.194;44001 B14208.195;44251 B14208.196;44258 B14208.197;44587 B14208.198;44063 B14208.199;44419 B14208.200;44427 B14208.201;44653 B14208.202;44431 B14208.203;44655 B14208.204;44661 B14208.205;44753 B14208.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-367569) 67108864, degreeTerms% "12174 1;12179 -1;22619 -1;23378 -1;28971 -1;31105 -1;28975 -1;31107 -1;35873 -1;37988 -1;30782 -1;31192 -1;37932 -1;38072 -1;37935 -1;38074 -1;43686 -1;43709 -1;38629 -1;43990 -1;41517 -1;44250 -1;41519 -1;44251 -1;42907 -1;44587 -1;44347 -1;44419 -1;44609 -1;44653 -1;44611 -1;44655 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12179 B14208.174;22619 B14208.207;23378 B14208.176;28971 B14208.208;31105 B14208.178;28975 B14208.209;31107 B14208.180;35873 B14208.210;37988 B14208.182;30782 B14208.211;31192 B14208.184;37932 B14208.212;38072 B14208.186;37935 B14208.213;38074 B14208.188;43686 B14208.214;43709 B14208.190;38629 B14208.215;43990 B14208.192;41517 B14208.216;44250 B14208.194;41519 B14208.217;44251 B14208.196;42907 B14208.218;44587 B14208.198;44347 B14208.219;44419 B14208.200;44609 B14208.220;44653 B14208.202;44611 B14208.221;44655 B14208.204;44707 B14208.222;44753 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-66817) 33554432, degreeTerms% "12174 1;12178 -1;22632 -1;23385 -1;28971 -1;31105 -1;28989 -1;31113 -1;35873 -1;37988 -1;30788 -1;31199 -1;37932 -1;38072 -1;37940 -1;38079 -1;43686 -1;43709 -1;38635 -1;43998 -1;41517 -1;44250 -1;41532 -1;44258 -1;42907 -1;44587 -1;44355 -1;44427 -1;44609 -1;44653 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12178 B14208.174;22632 B14208.224;23385 B14208.177;28971 B14208.208;31105 B14208.178;28989 B14208.225;31113 B14208.181;35873 B14208.210;37988 B14208.182;30788 B14208.226;31199 B14208.185;37932 B14208.212;38072 B14208.186;37940 B14208.227;38079 B14208.189;43686 B14208.214;43709 B14208.190;38635 B14208.228;43998 B14208.193;41517 B14208.216;44250 B14208.194;41532 B14208.229;44258 B14208.197;42907 B14208.218;44587 B14208.198;44355 B14208.230;44427 B14208.201;44609 B14208.220;44653 B14208.202;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-330089) 33554432, degreeTerms% "12174 1;12177 -1;22646 -1;23389 -1;28975 -1;31107 -1;28989 -1;31113 -1;35873 -1;37988 -1;30793 -1;31204 -1;37935 -1;38074 -1;37940 -1;38079 -1;43686 -1;43709 -1;38658 -1;44001 -1;41519 -1;44251 -1;41532 -1;44258 -1;42907 -1;44587 -1;44359 -1;44431 -1;44611 -1;44655 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12177 B14208.174;22646 B14208.244;23389 B14208.179;28975 B14208.209;31107 B14208.180;28989 B14208.225;31113 B14208.181;35873 B14208.210;37988 B14208.182;30793 B14208.233;31204 B14208.187;37935 B14208.213;38074 B14208.188;37940 B14208.227;38079 B14208.189;43686 B14208.214;43709 B14208.190;38658 B14208.237;44001 B14208.195;41519 B14208.217;44251 B14208.196;41532 B14208.229;44258 B14208.197;42907 B14208.218;44587 B14208.198;44359 B14208.235;44431 B14208.203;44611 B14208.221;44655 B14208.204;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-10703) 4194304, degreeTerms% "12174 1;12176 -1;23173 -1;23426 -1;30782 -1;31192 -1;30788 -1;31199 -1;37932 -1;38072 -1;30793 -1;31204 -1;37935 -1;38074 -1;37940 -1;38079 -1;43686 -1;43709 -1;44039 -1;44063 -1;44347 -1;44419 -1;44355 -1;44427 -1;44609 -1;44653 -1;44359 -1;44431 -1;44611 -1;44655 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12176 B14208.174;23173 B14208.232;23426 B14208.183;30782 B14208.211;31192 B14208.184;30788 B14208.226;31199 B14208.185;37932 B14208.212;38072 B14208.186;30793 B14208.233;31204 B14208.187;37935 B14208.213;38074 B14208.188;37940 B14208.227;38079 B14208.189;43686 B14208.214;43709 B14208.190;44039 B14208.271;44063 B14208.199;44347 B14208.219;44419 B14208.200;44355 B14208.230;44427 B14208.201;44609 B14208.220;44653 B14208.202;44359 B14208.235;44431 B14208.203;44611 B14208.221;44655 B14208.204;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-308937) 33554432, degreeTerms% "12174 1;12175 -1;37870 -1;43788 -1;38629 -1;43990 -1;38635 -1;43998 -1;41517 -1;44250 -1;38658 -1;44001 -1;41519 -1;44251 -1;41532 -1;44258 -1;42907 -1;44587 -1;44039 -1;44063 -1;44347 -1;44419 -1;44355 -1;44427 -1;44609 -1;44653 -1;44359 -1;44431 -1;44611 -1;44655 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12175 B14208.174;37870 B14208.236;43788 B14208.191;38629 B14208.215;43990 B14208.192;38635 B14208.228;43998 B14208.193;41517 B14208.216;44250 B14208.194;38658 B14208.237;44001 B14208.195;41519 B14208.217;44251 B14208.196;41532 B14208.229;44258 B14208.197;42907 B14208.218;44587 B14208.198;44039 B14208.271;44063 B14208.199;44347 B14208.219;44419 B14208.200;44355 B14208.230;44427 B14208.201;44609 B14208.220;44653 B14208.202;44359 B14208.235;44431 B14208.203;44611 B14208.221;44655 B14208.204;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1599487) 67108864, degreeTerms% "12181 1;12185 -1;21600 -1;23397 -3;31123 -3;37994 -1;23435 -1;31215 -3;38084 -3;43710 -1;43776 -1;44002 -3;44260 -3;44588 -1;44066 -1;44433 -3;44664 -3;44754 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12185 B14208.174;21600 B14208.175;23397 B14208.176;23397 B14208.177;31123 B14208.178;23397 B14208.179;31123 B14208.180;31123 B14208.181;37994 B14208.182;23435 B14208.183;31215 B14208.184;31215 B14208.185;38084 B14208.186;31215 B14208.187;38084 B14208.188;38084 B14208.189;43710 B14208.190;43776 B14208.191;44002 B14208.192;44002 B14208.193;44260 B14208.194;44002 B14208.195;44260 B14208.196;44260 B14208.197;44588 B14208.198;44066 B14208.199;44433 B14208.200;44433 B14208.201;44664 B14208.202;44433 B14208.203;44664 B14208.204;44664 B14208.205;44754 B14208.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1169) 8388608, degreeTerms% "12181 1;12184 -1;22647 -1;23397 -1;29000 -2;31123 -2;35880 -1;37994 -1;30796 -1;31215 -1;37945 -2;38084 -2;43688 -1;43710 -1;38643 -1;44002 -1;41543 -2;44260 -2;42913 -1;44588 -1;44361 -1;44433 -1;44620 -2;44664 -2;44708 -1;44754 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12184 B14208.272;22647 B14208.207;23397 B14208.176;29000 B14208.208;31123 B14208.178;29000 B14208.209;31123 B14208.180;35880 B14208.210;37994 B14208.182;30796 B14208.211;31215 B14208.184;37945 B14208.212;38084 B14208.186;37945 B14208.213;38084 B14208.188;43688 B14208.214;43710 B14208.190;38643 B14208.215;44002 B14208.192;41543 B14208.216;44260 B14208.194;41543 B14208.217;44260 B14208.196;42913 B14208.218;44588 B14208.198;44361 B14208.219;44433 B14208.200;44620 B14208.220;44664 B14208.202;44620 B14208.221;44664 B14208.204;44708 B14208.222;44754 B14208.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1169) 8388608, degreeTerms% "12181 1;12184 -1;22647 -1;23397 -1;29000 -2;31123 -2;35880 -1;37994 -1;30796 -1;31215 -1;37945 -2;38084 -2;43688 -1;43710 -1;38643 -1;44002 -1;41543 -2;44260 -2;42913 -1;44588 -1;44361 -1;44433 -1;44620 -2;44664 -2;44708 -1;44754 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (1169) 8388608, degreeTerms% "12181 1;12184 -1;22647 -1;23397 -1;29000 -2;31123 -2;35880 -1;37994 -1;30796 -1;31215 -1;37945 -2;38084 -2;43688 -1;43710 -1;38643 -1;44002 -1;41543 -2;44260 -2;42913 -1;44588 -1;44361 -1;44433 -1;44620 -2;44664 -2;44708 -1;44754 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1179151) 67108864, degreeTerms% "12181 1;12183 -1;23177 -1;23435 -1;30796 -3;31215 -3;37945 -3;38084 -3;43688 -1;43710 -1;44042 -1;44066 -1;44361 -3;44433 -3;44620 -3;44664 -3;44708 -1;44754 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12183 B14208.174;23177 B14208.232;23435 B14208.183;30796 B14208.211;31215 B14208.184;30796 B14208.226;31215 B14208.185;37945 B14208.212;38084 B14208.186;30796 B14208.233;31215 B14208.187;37945 B14208.213;38084 B14208.188;37945 B14208.227;38084 B14208.189;43688 B14208.214;43710 B14208.190;44042 B14208.234;44066 B14208.199;44361 B14208.219;44433 B14208.200;44361 B14208.230;44433 B14208.201;44620 B14208.220;44664 B14208.202;44361 B14208.235;44433 B14208.203;44620 B14208.221;44664 B14208.204;44620 B14208.231;44664 B14208.205;44708 B14208.222;44754 B14208.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-198573) 8388608, degreeTerms% "12181 1;12182 -1;37852 -1;43776 -1;38643 -3;44002 -3;41543 -3;44260 -3;42913 -1;44588 -1;44042 -1;44066 -1;44361 -3;44433 -3;44620 -3;44664 -3;44708 -1;44754 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12182 B14208.174;37852 B14208.236;43776 B14208.191;38643 B14208.215;44002 B14208.192;38643 B14208.228;44002 B14208.193;41543 B14208.216;44260 B14208.194;38643 B14208.237;44002 B14208.195;41543 B14208.217;44260 B14208.196;41543 B14208.229;44260 B14208.197;42913 B14208.218;44588 B14208.198;44042 B14208.234;44066 B14208.199;44361 B14208.219;44433 B14208.200;44361 B14208.230;44433 B14208.201;44620 B14208.220;44664 B14208.202;44361 B14208.235;44433 B14208.203;44620 B14208.221;44664 B14208.204;44620 B14208.231;44664 B14208.205;44708 B14208.222;44754 B14208.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-772431) 67108864, degreeTerms% "12186 1;12191 -1;21602 -1;23398 -2;31124 -1;23401 -1;31125 -2;37995 -1;23438 -1;31217 -2;38085 -1;31221 -1;38087 -2;43711 -1;43780 -1;44005 -2;44263 -1;44007 -1;44264 -2;44590 -1;44070 -1;44438 -2;44666 -1;44440 -1;44668 -2;44755 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12191 B14208.174;21602 B14208.175;23398 B14208.176;23398 B14208.177;31124 B14208.178;23401 B14208.179;31125 B14208.180;31125 B14208.181;37995 B14208.182;23438 B14208.183;31217 B14208.184;31217 B14208.185;38085 B14208.186;31221 B14208.187;38087 B14208.188;38087 B14208.189;43711 B14208.190;43780 B14208.191;44005 B14208.192;44005 B14208.193;44263 B14208.194;44007 B14208.195;44264 B14208.196;44264 B14208.197;44590 B14208.198;44070 B14208.199;44438 B14208.200;44438 B14208.201;44666 B14208.202;44440 B14208.203;44668 B14208.204;44668 B14208.205;44755 B14208.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2221) 33554432, degreeTerms% "12186 1;12190 -1;22626 -1;23398 -1;28963 -1;31124 -1;28983 -1;31125 -1;35869 -1;37995 -1;30798 -1;31217 -1;37946 -1;38085 -1;37948 -1;38087 -1;43689 -1;43711 -1;38615 -1;44005 -1;41498 -1;44263 -1;41510 -1;44264 -1;42901 -1;44590 -1;44366 -1;44438 -1;44622 -1;44666 -1;44624 -1;44668 -1;44709 -1;44755 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12190 B14208.243;22626 B14208.207;23398 B14208.176;28963 B14208.208;31124 B14208.178;28983 B14208.209;31125 B14208.180;35869 B14208.210;37995 B14208.182;30798 B14208.211;31217 B14208.184;37946 B14208.212;38085 B14208.186;37948 B14208.213;38087 B14208.188;43689 B14208.214;43711 B14208.190;38615 B14208.215;44005 B14208.192;41498 B14208.216;44263 B14208.194;41510 B14208.217;44264 B14208.196;42901 B14208.218;44590 B14208.198;44366 B14208.219;44438 B14208.200;44622 B14208.220;44666 B14208.202;44624 B14208.221;44668 B14208.204;44709 B14208.222;44755 B14208.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (2221) 33554432, degreeTerms% "12186 1;12190 -1;22626 -1;23398 -1;28963 -1;31124 -1;28983 -1;31125 -1;35869 -1;37995 -1;30798 -1;31217 -1;37946 -1;38085 -1;37948 -1;38087 -1;43689 -1;43711 -1;38615 -1;44005 -1;41498 -1;44263 -1;41510 -1;44264 -1;42901 -1;44590 -1;44366 -1;44438 -1;44622 -1;44666 -1;44624 -1;44668 -1;44709 -1;44755 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (255747) 67108864, degreeTerms% "12186 1;12189 -1;22648 -1;23401 -1;28983 -2;31125 -2;35869 -1;37995 -1;30802 -1;31221 -1;37948 -2;38087 -2;43689 -1;43711 -1;38645 -1;44007 -1;41510 -2;44264 -2;42901 -1;44590 -1;44368 -1;44440 -1;44624 -2;44668 -2;44709 -1;44755 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12189 B14208.174;22648 B14208.244;23401 B14208.179;28983 B14208.209;31125 B14208.180;28983 B14208.225;31125 B14208.181;35869 B14208.210;37995 B14208.182;30802 B14208.233;31221 B14208.187;37948 B14208.213;38087 B14208.188;37948 B14208.227;38087 B14208.189;43689 B14208.214;43711 B14208.190;38645 B14208.237;44007 B14208.195;41510 B14208.217;44264 B14208.196;41510 B14208.229;44264 B14208.197;42901 B14208.218;44590 B14208.198;44368 B14208.235;44440 B14208.203;44624 B14208.221;44668 B14208.204;44624 B14208.231;44668 B14208.205;44709 B14208.222;44755 B14208.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (10805) 4194304, degreeTerms% "12186 1;12188 -1;23179 -1;23438 -1;30798 -2;31217 -2;37946 -1;38085 -1;30802 -1;31221 -1;37948 -2;38087 -2;43689 -1;43711 -1;44045 -1;44070 -1;44366 -2;44438 -2;44622 -1;44666 -1;44368 -1;44440 -1;44624 -2;44668 -2;44709 -1;44755 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12188 B14208.174;23179 B14208.232;23438 B14208.183;30798 B14208.211;31217 B14208.184;30798 B14208.226;31217 B14208.185;37946 B14208.212;38085 B14208.186;30802 B14208.233;31221 B14208.187;37948 B14208.213;38087 B14208.188;37948 B14208.227;38087 B14208.189;43689 B14208.214;43711 B14208.190;44045 B14208.234;44070 B14208.199;44366 B14208.219;44438 B14208.200;44366 B14208.230;44438 B14208.201;44622 B14208.220;44666 B14208.202;44368 B14208.235;44440 B14208.203;44624 B14208.221;44668 B14208.204;44624 B14208.231;44668 B14208.205;44709 B14208.222;44755 B14208.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-624185) 67108864, degreeTerms% "12186 1;12187 -1;37854 -1;43780 -1;38615 -2;44005 -2;41498 -1;44263 -1;38645 -1;44007 -1;41510 -2;44264 -2;42901 -1;44590 -1;44045 -1;44070 -1;44366 -2;44438 -2;44622 -1;44666 -1;44368 -1;44440 -1;44624 -2;44668 -2;44709 -1;44755 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12187 B14208.174;37854 B14208.236;43780 B14208.191;38615 B14208.215;44005 B14208.192;38615 B14208.228;44005 B14208.193;41498 B14208.216;44263 B14208.194;38645 B14208.237;44007 B14208.195;41510 B14208.217;44264 B14208.196;41510 B14208.229;44264 B14208.197;42901 B14208.218;44590 B14208.198;44045 B14208.234;44070 B14208.199;44366 B14208.219;44438 B14208.200;44366 B14208.230;44438 B14208.201;44622 B14208.220;44666 B14208.202;44368 B14208.235;44440 B14208.203;44624 B14208.221;44668 B14208.204;44624 B14208.231;44668 B14208.205;44709 B14208.222;44755 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-224675) 33554432, degreeTerms% "12192 1;12197 -1;21603 -1;23399 -1;23402 -2;31126 -2;31128 -1;37997 -1;23436 -1;31216 -1;31219 -2;38086 -2;38088 -1;43712 -1;43781 -1;44006 -1;44008 -2;44265 -2;44266 -1;44591 -1;44069 -1;44437 -1;44439 -2;44667 -2;44669 -1;44756 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12197 B14208.174;21603 B14208.175;23399 B14208.176;23402 B14208.177;31126 B14208.178;23402 B14208.179;31126 B14208.180;31128 B14208.181;37997 B14208.182;23436 B14208.183;31216 B14208.184;31219 B14208.185;38086 B14208.186;31219 B14208.187;38086 B14208.188;38088 B14208.189;43712 B14208.190;43781 B14208.191;44006 B14208.192;44008 B14208.193;44265 B14208.194;44008 B14208.195;44265 B14208.196;44266 B14208.197;44591 B14208.198;44069 B14208.199;44437 B14208.200;44439 B14208.201;44667 B14208.202;44439 B14208.203;44667 B14208.204;44669 B14208.205;44756 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1059649) 67108864, degreeTerms% "12192 1;12196 -1;22633 -1;23399 -1;28990 -2;31126 -2;35879 -1;37997 -1;30797 -1;31216 -1;37947 -2;38086 -2;43690 -1;43712 -1;38632 -1;44006 -1;41534 -2;44265 -2;42912 -1;44591 -1;44365 -1;44437 -1;44623 -2;44667 -2;44710 -1;44756 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12196 B14208.174;22633 B14208.207;23399 B14208.176;28990 B14208.208;31126 B14208.178;28990 B14208.209;31126 B14208.180;35879 B14208.210;37997 B14208.182;30797 B14208.211;31216 B14208.184;37947 B14208.212;38086 B14208.186;37947 B14208.213;38086 B14208.188;43690 B14208.214;43712 B14208.190;38632 B14208.215;44006 B14208.192;41534 B14208.216;44265 B14208.194;41534 B14208.217;44265 B14208.196;42912 B14208.218;44591 B14208.198;44365 B14208.219;44437 B14208.200;44623 B14208.220;44667 B14208.202;44623 B14208.221;44667 B14208.204;44710 B14208.222;44756 B14208.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-446357) 33554432, degreeTerms% "12192 1;12195 -1;22649 -1;23402 -1;28990 -1;31126 -1;29001 -1;31128 -1;35879 -1;37997 -1;30800 -1;31219 -1;37947 -1;38086 -1;37950 -1;38088 -1;43690 -1;43712 -1;38647 -1;44008 -1;41534 -1;44265 -1;41541 -1;44266 -1;42912 -1;44591 -1;44367 -1;44439 -1;44623 -1;44667 -1;44625 -1;44669 -1;44710 -1;44756 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12195 B14208.223;22649 B14208.224;23402 B14208.177;28990 B14208.208;31126 B14208.178;29001 B14208.225;31128 B14208.181;35879 B14208.210;37997 B14208.182;30800 B14208.226;31219 B14208.185;37947 B14208.212;38086 B14208.186;37950 B14208.227;38088 B14208.189;43690 B14208.214;43712 B14208.190;38647 B14208.228;44008 B14208.193;41534 B14208.216;44265 B14208.194;41541 B14208.229;44266 B14208.197;42912 B14208.218;44591 B14208.198;44367 B14208.230;44439 B14208.201;44623 B14208.220;44667 B14208.202;44625 B14208.231;44669 B14208.205;44710 B14208.222;44756 B14208.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-446357) 33554432, degreeTerms% "12192 1;12195 -1;22649 -1;23402 -1;28990 -1;31126 -1;29001 -1;31128 -1;35879 -1;37997 -1;30800 -1;31219 -1;37947 -1;38086 -1;37950 -1;38088 -1;43690 -1;43712 -1;38647 -1;44008 -1;41534 -1;44265 -1;41541 -1;44266 -1;42912 -1;44591 -1;44367 -1;44439 -1;44623 -1;44667 -1;44625 -1;44669 -1;44710 -1;44756 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-59551) 16777216, degreeTerms% "12192 1;12194 -1;23174 -1;23436 -1;30797 -1;31216 -1;30800 -2;31219 -2;37947 -2;38086 -2;37950 -1;38088 -1;43690 -1;43712 -1;44036 -1;44069 -1;44365 -1;44437 -1;44367 -2;44439 -2;44623 -2;44667 -2;44625 -1;44669 -1;44710 -1;44756 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12194 B14208.174;23174 B14208.273;23436 B14208.183;30797 B14208.211;31216 B14208.184;30800 B14208.226;31219 B14208.185;37947 B14208.212;38086 B14208.186;30800 B14208.233;31219 B14208.187;37947 B14208.213;38086 B14208.188;37950 B14208.227;38088 B14208.189;43690 B14208.214;43712 B14208.190;44036 B14208.248;44069 B14208.199;44365 B14208.219;44437 B14208.200;44367 B14208.230;44439 B14208.201;44623 B14208.220;44667 B14208.202;44367 B14208.235;44439 B14208.203;44623 B14208.221;44667 B14208.204;44625 B14208.231;44669 B14208.205;44710 B14208.222;44756 B14208.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (151253) 67108864, degreeTerms% "12192 1;12193 -1;37856 -1;43781 -1;38632 -1;44006 -1;38647 -2;44008 -2;41534 -2;44265 -2;41541 -1;44266 -1;42912 -1;44591 -1;44036 -1;44069 -1;44365 -1;44437 -1;44367 -2;44439 -2;44623 -2;44667 -2;44625 -1;44669 -1;44710 -1;44756 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12193 B14208.174;37856 B14208.236;43781 B14208.191;38632 B14208.215;44006 B14208.192;38647 B14208.228;44008 B14208.193;41534 B14208.216;44265 B14208.194;38647 B14208.237;44008 B14208.195;41534 B14208.217;44265 B14208.196;41541 B14208.229;44266 B14208.197;42912 B14208.218;44591 B14208.198;44036 B14208.248;44069 B14208.199;44365 B14208.219;44437 B14208.200;44367 B14208.230;44439 B14208.201;44623 B14208.220;44667 B14208.202;44367 B14208.235;44439 B14208.203;44623 B14208.221;44667 B14208.204;44625 B14208.231;44669 B14208.205;44710 B14208.222;44756 B14208.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-197817) 33554432, degreeTerms% "03642 1;03643 -1;12203 -1;14107 -2;15262 -1;14305 -1;15291 -2;15701 -1;14393 -1;15569 -2;15820 -1;15697 -1;15833 -2;15888 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03643 B14208.142;12203 B14208.172;14107 B14208.163;14107 B14208.170;15262 B14208.253;14305 B14208.173;15291 B14208.247;15291 B14208.171;15701 B14208.274;14393 B14208.151;15569 B14208.152;15569 B14208.153;15820 B14208.252;15697 B14208.155;15833 B14208.246;15833 B14208.157;15888 B14208.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-294527) 67108864, degreeTerms% "03642 1;03649 -1;09360 -1;14107 -1;11608 -1;15262 -1;11638 -1;15291 -1;11905 -1;15701 -1;14104 -1;15569 -1;15261 -1;15820 -1;15289 -1;15833 -1;15700 -1;15888 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03649 B14208.240;09360 B14208.159;11608 B14208.160;11638 B14208.161;11905 B14208.275;14104 B14208.144;15261 B14208.250;15289 B14208.245;15700 B14208.150;14107 B14208.163;15262 B14208.253;15291 B14208.247;15701 B14208.274;15569 B14208.152;15820 B14208.252;15833 B14208.246;15888 B14208.158"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-294527) 67108864, degreeTerms% "03642 1;03649 -1;09360 -1;14107 -1;11608 -1;15262 -1;11638 -1;15291 -1;11905 -1;15701 -1;14104 -1;15569 -1;15261 -1;15820 -1;15289 -1;15833 -1;15700 -1;15888 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-723657) 67108864, degreeTerms% "03642 1;03646 -1;09458 -1;14305 -1;11638 -2;15291 -2;11905 -1;15701 -1;14303 -1;15697 -1;15289 -2;15833 -2;15700 -1;15888 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03646 B14208.142;09458 B14208.241;11638 B14208.161;11638 B14208.169;11905 B14208.275;14303 B14208.147;15289 B14208.245;15289 B14208.149;15700 B14208.150;14305 B14208.173;15291 B14208.247;15291 B14208.171;15701 B14208.274;15697 B14208.155;15833 B14208.246;15833 B14208.157;15888 B14208.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-110735) 33554432, degreeTerms% "03642 1;03644 -1;12200 -1;14393 -1;14104 -2;15569 -2;15261 -1;15820 -1;14303 -1;15697 -1;15289 -2;15833 -2;15700 -1;15888 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03644 B14208.142;12200 B14208.143;14104 B14208.144;14104 B14208.145;15261 B14208.250;14303 B14208.147;15289 B14208.245;15289 B14208.149;15700 B14208.150;14393 B14208.151;15569 B14208.152;15569 B14208.153;15820 B14208.252;15697 B14208.155;15833 B14208.246;15833 B14208.157;15888 B14208.158"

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
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-214933) 33554432, degreeTerms% "12198 1;12203 -1;21604 -1;23403 -2;31129 -1;23417 -1;31134 -2;37998 -1;23446 -1;31228 -2;38089 -1;31245 -1;38098 -2;43713 -1;43792 -1;44020 -2;44281 -1;44029 -1;44285 -2;44592 -1;44082 -1;44463 -2;44670 -1;44471 -1;44673 -2;44757 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12203 B14208.174;21604 B14208.175;23403 B14208.176;23403 B14208.177;31129 B14208.178;23417 B14208.179;31134 B14208.180;31134 B14208.181;37998 B14208.182;23446 B14208.183;31228 B14208.184;31228 B14208.185;38089 B14208.186;31245 B14208.187;38098 B14208.188;38098 B14208.189;43713 B14208.190;43792 B14208.191;44020 B14208.192;44020 B14208.193;44281 B14208.194;44029 B14208.195;44285 B14208.196;44285 B14208.197;44592 B14208.198;44082 B14208.199;44463 B14208.200;44463 B14208.201;44670 B14208.202;44471 B14208.203;44673 B14208.276;44673 B14208.277;44757 B14208.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-123805) 16777216, degreeTerms% "12198 1;12202 -1;22620 -1;23403 -1;28957 -1;31129 -1;28976 -1;31134 -1;35863 -1;37998 -1;30809 -1;31228 -1;37952 -1;38089 -1;37966 -1;38098 -1;43692 -1;43713 -1;38610 -1;44020 -1;41491 -1;44281 -1;41500 -1;44285 -1;42895 -1;44592 -1;44391 -1;44463 -1;44626 -1;44670 -1;44629 -1;44673 -1;44711 -1;44757 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12202 B14208.243;22620 B14208.207;23403 B14208.176;28957 B14208.208;31129 B14208.178;28976 B14208.209;31134 B14208.180;35863 B14208.210;37998 B14208.182;30809 B14208.211;31228 B14208.184;37952 B14208.212;38089 B14208.186;37966 B14208.213;38098 B14208.188;43692 B14208.214;43713 B14208.190;38610 B14208.215;44020 B14208.192;41491 B14208.216;44281 B14208.194;41500 B14208.217;44285 B14208.196;42895 B14208.218;44592 B14208.198;44391 B14208.219;44463 B14208.200;44626 B14208.220;44670 B14208.202;44629 B14208.278;44673 B14208.276;44711 B14208.222;44757 B14208.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-123805) 16777216, degreeTerms% "12198 1;12202 -1;22620 -1;23403 -1;28957 -1;31129 -1;28976 -1;31134 -1;35863 -1;37998 -1;30809 -1;31228 -1;37952 -1;38089 -1;37966 -1;38098 -1;43692 -1;43713 -1;38610 -1;44020 -1;41491 -1;44281 -1;41500 -1;44285 -1;42895 -1;44592 -1;44391 -1;44463 -1;44626 -1;44670 -1;44629 -1;44673 -1;44711 -1;44757 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-138705) 33554432, degreeTerms% "12198 1;12201 -1;22650 -1;23417 -1;28976 -2;31134 -2;35863 -1;37998 -1;30826 -1;31245 -1;37966 -2;38098 -2;43692 -1;43713 -1;38652 -1;44029 -1;41500 -2;44285 -2;42895 -1;44592 -1;44399 -1;44471 -1;44629 -2;44673 -2;44711 -1;44757 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12201 B14208.174;22650 B14208.244;23417 B14208.179;28976 B14208.209;31134 B14208.180;28976 B14208.225;31134 B14208.181;35863 B14208.210;37998 B14208.182;30826 B14208.233;31245 B14208.187;37966 B14208.213;38098 B14208.188;37966 B14208.227;38098 B14208.189;43692 B14208.214;43713 B14208.190;38652 B14208.237;44029 B14208.195;41500 B14208.217;44285 B14208.196;41500 B14208.229;44285 B14208.197;42895 B14208.218;44592 B14208.198;44399 B14208.235;44471 B14208.203;44629 B14208.278;44673 B14208.276;44629 B14208.279;44673 B14208.277;44711 B14208.222;44757 B14208.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-543689) 67108864, degreeTerms% "12198 1;12200 -1;23180 -1;23446 -1;30809 -2;31228 -2;37952 -1;38089 -1;30826 -1;31245 -1;37966 -2;38098 -2;43692 -1;43713 -1;44048 -1;44082 -1;44391 -2;44463 -2;44626 -1;44670 -1;44399 -1;44471 -1;44629 -2;44673 -2;44711 -1;44757 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12200 B14208.174;23180 B14208.232;23446 B14208.183;30809 B14208.211;31228 B14208.184;30809 B14208.226;31228 B14208.185;37952 B14208.212;38089 B14208.186;30826 B14208.233;31245 B14208.187;37966 B14208.213;38098 B14208.188;37966 B14208.227;38098 B14208.189;43692 B14208.214;43713 B14208.190;44048 B14208.248;44082 B14208.199;44391 B14208.219;44463 B14208.200;44391 B14208.230;44463 B14208.201;44626 B14208.220;44670 B14208.202;44399 B14208.235;44471 B14208.203;44629 B14208.278;44673 B14208.276;44629 B14208.279;44673 B14208.277;44711 B14208.222;44757 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1670155) 67108864, degreeTerms% "12198 1;12199 -1;37861 -1;43792 -1;38610 -2;44020 -2;41491 -1;44281 -1;38652 -1;44029 -1;41500 -2;44285 -2;42895 -1;44592 -1;44048 -1;44082 -1;44391 -2;44463 -2;44626 -1;44670 -1;44399 -1;44471 -1;44629 -2;44673 -2;44711 -1;44757 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12199 B14208.174;37861 B14208.236;43792 B14208.191;38610 B14208.215;44020 B14208.192;38610 B14208.228;44020 B14208.193;41491 B14208.216;44281 B14208.194;38652 B14208.237;44029 B14208.195;41500 B14208.217;44285 B14208.196;41500 B14208.229;44285 B14208.197;42895 B14208.218;44592 B14208.198;44048 B14208.248;44082 B14208.199;44391 B14208.219;44463 B14208.200;44391 B14208.230;44463 B14208.201;44626 B14208.220;44670 B14208.202;44399 B14208.235;44471 B14208.203;44629 B14208.278;44673 B14208.276;44629 B14208.279;44673 B14208.277;44711 B14208.222;44757 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-660833) 67108864, degreeTerms% "03654 1;03655 -1;12209 -1;14113 -1;14155 -2;15267 -2;15317 -1;15706 -1;14398 -1;15574 -1;15607 -2;15823 -2;15849 -1;15892 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03655 B14208.142;12209 B14208.172;14113 B14208.163;14155 B14208.170;15267 B14208.253;14155 B14208.173;15267 B14208.247;15317 B14208.171;15706 B14208.274;14398 B14208.151;15574 B14208.152;15607 B14208.153;15823 B14208.252;15607 B14208.155;15823 B14208.246;15849 B14208.157;15892 B14208.158"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-109701) 16777216, degreeTerms% "03654 1;03662 -1;09366 -1;14113 -1;11613 -2;15267 -2;11909 -1;15706 -1;14111 -1;15574 -1;15265 -2;15823 -2;15705 -1;15892 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03662 B14208.142;09366 B14208.159;11613 B14208.160;11613 B14208.161;11909 B14208.275;14111 B14208.144;15265 B14208.250;15265 B14208.245;15705 B14208.150;14113 B14208.163;15267 B14208.253;15267 B14208.247;15706 B14208.274;15574 B14208.152;15823 B14208.252;15823 B14208.246;15892 B14208.158"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1072061) 67108864, degreeTerms% "03654 1;03658 -1;09384 -1;14155 -1;11613 -1;15267 -1;11657 -1;15317 -1;11909 -1;15706 -1;14152 -1;15607 -1;15265 -1;15823 -1;15315 -1;15849 -1;15705 -1;15892 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03658 B14208.167;09384 B14208.168;11613 B14208.160;11657 B14208.169;11909 B14208.275;14152 B14208.145;15265 B14208.250;15315 B14208.149;15705 B14208.150;14155 B14208.170;15267 B14208.253;15317 B14208.171;15706 B14208.274;15607 B14208.153;15823 B14208.252;15849 B14208.157;15892 B14208.158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1072061) 67108864, degreeTerms% "03654 1;03658 -1;09384 -1;14155 -1;11613 -1;15267 -1;11657 -1;15317 -1;11909 -1;15706 -1;14152 -1;15607 -1;15265 -1;15823 -1;15315 -1;15849 -1;15705 -1;15892 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-81763) 4194304, degreeTerms% "03654 1;03656 -1;12206 -1;14398 -1;14111 -1;15574 -1;14152 -2;15607 -2;15265 -2;15823 -2;15315 -1;15849 -1;15705 -1;15892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03656 B14208.142;12206 B14208.143;14111 B14208.144;14152 B14208.145;15265 B14208.250;14152 B14208.147;15265 B14208.245;15315 B14208.149;15705 B14208.150;14398 B14208.151;15574 B14208.152;15607 B14208.153;15823 B14208.252;15607 B14208.155;15823 B14208.246;15849 B14208.157;15892 B14208.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-133581) 16777216, degreeTerms% "12204 1;12209 -1;21605 -1;23404 -1;23407 -2;31130 -2;31137 -1;37999 -1;23447 -1;31229 -1;31234 -2;38091 -2;38100 -1;43714 -1;43793 -1;44021 -1;44023 -2;44282 -2;44287 -1;44593 -1;44083 -1;44464 -1;44467 -2;44671 -2;44675 -1;44758 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12209 B14208.174;21605 B14208.175;23404 B14208.176;23407 B14208.177;31130 B14208.178;23407 B14208.179;31130 B14208.180;31137 B14208.181;37999 B14208.182;23447 B14208.183;31229 B14208.184;31234 B14208.185;38091 B14208.186;31234 B14208.187;38091 B14208.188;38100 B14208.189;43714 B14208.190;43793 B14208.191;44021 B14208.192;44023 B14208.193;44282 B14208.194;44023 B14208.195;44282 B14208.196;44287 B14208.197;44593 B14208.198;44083 B14208.199;44464 B14208.200;44467 B14208.201;44671 B14208.280;44467 B14208.203;44671 B14208.276;44675 B14208.277;44758 B14208.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-12633) 33554432, degreeTerms% "12204 1;12208 -1;22621 -1;23404 -1;28959 -2;31130 -2;35864 -1;37999 -1;30810 -1;31229 -1;37954 -2;38091 -2;43693 -1;43714 -1;38611 -1;44021 -1;41492 -2;44282 -2;42896 -1;44593 -1;44392 -1;44464 -1;44627 -2;44671 -2;44712 -1;44758 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12208 B14208.174;22621 B14208.207;23404 B14208.176;28959 B14208.208;31130 B14208.178;28959 B14208.209;31130 B14208.180;35864 B14208.210;37999 B14208.182;30810 B14208.211;31229 B14208.184;37954 B14208.212;38091 B14208.186;37954 B14208.213;38091 B14208.188;43693 B14208.214;43714 B14208.190;38611 B14208.215;44021 B14208.192;41492 B14208.216;44282 B14208.194;41492 B14208.217;44282 B14208.196;42896 B14208.218;44593 B14208.198;44392 B14208.219;44464 B14208.200;44627 B14208.281;44671 B14208.280;44627 B14208.278;44671 B14208.276;44712 B14208.222;44758 B14208.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (49225) 8388608, degreeTerms% "12204 1;12207 -1;22627 -1;23407 -1;28959 -1;31130 -1;28979 -1;31137 -1;35864 -1;37999 -1;30815 -1;31234 -1;37954 -1;38091 -1;37968 -1;38100 -1;43693 -1;43714 -1;38617 -1;44023 -1;41492 -1;44282 -1;41504 -1;44287 -1;42896 -1;44593 -1;44395 -1;44467 -1;44627 -1;44671 -1;44631 -1;44675 -1;44712 -1;44758 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12207 B14208.223;22627 B14208.224;23407 B14208.177;28959 B14208.208;31130 B14208.178;28979 B14208.225;31137 B14208.181;35864 B14208.210;37999 B14208.182;30815 B14208.226;31234 B14208.185;37954 B14208.212;38091 B14208.186;37968 B14208.227;38100 B14208.189;43693 B14208.214;43714 B14208.190;38617 B14208.228;44023 B14208.193;41492 B14208.216;44282 B14208.194;41504 B14208.229;44287 B14208.197;42896 B14208.218;44593 B14208.198;44395 B14208.230;44467 B14208.201;44627 B14208.281;44671 B14208.280;44631 B14208.279;44675 B14208.277;44712 B14208.222;44758 B14208.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (49225) 8388608, degreeTerms% "12204 1;12207 -1;22627 -1;23407 -1;28959 -1;31130 -1;28979 -1;31137 -1;35864 -1;37999 -1;30815 -1;31234 -1;37954 -1;38091 -1;37968 -1;38100 -1;43693 -1;43714 -1;38617 -1;44023 -1;41492 -1;44282 -1;41504 -1;44287 -1;42896 -1;44593 -1;44395 -1;44467 -1;44627 -1;44671 -1;44631 -1;44675 -1;44712 -1;44758 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-684537) 67108864, degreeTerms% "12204 1;12206 -1;23181 -1;23447 -1;30810 -1;31229 -1;30815 -2;31234 -2;37954 -2;38091 -2;37968 -1;38100 -1;43693 -1;43714 -1;44049 -1;44083 -1;44392 -1;44464 -1;44395 -2;44467 -2;44627 -2;44671 -2;44631 -1;44675 -1;44712 -1;44758 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12206 B14208.174;23181 B14208.232;23447 B14208.183;30810 B14208.211;31229 B14208.184;30815 B14208.226;31234 B14208.185;37954 B14208.212;38091 B14208.186;30815 B14208.233;31234 B14208.187;37954 B14208.213;38091 B14208.188;37968 B14208.227;38100 B14208.189;43693 B14208.214;43714 B14208.190;44049 B14208.248;44083 B14208.199;44392 B14208.219;44464 B14208.200;44395 B14208.230;44467 B14208.201;44627 B14208.281;44671 B14208.280;44395 B14208.235;44467 B14208.203;44627 B14208.278;44671 B14208.276;44631 B14208.279;44675 B14208.277;44712 B14208.222;44758 B14208.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-746725) 67108864, degreeTerms% "12204 1;12205 -1;37862 -1;43793 -1;38611 -1;44021 -1;38617 -2;44023 -2;41492 -2;44282 -2;41504 -1;44287 -1;42896 -1;44593 -1;44049 -1;44083 -1;44392 -1;44464 -1;44395 -2;44467 -2;44627 -2;44671 -2;44631 -1;44675 -1;44712 -1;44758 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12205 B14208.174;37862 B14208.236;43793 B14208.191;38611 B14208.215;44021 B14208.192;38617 B14208.228;44023 B14208.193;41492 B14208.216;44282 B14208.194;38617 B14208.237;44023 B14208.195;41492 B14208.217;44282 B14208.196;41504 B14208.229;44287 B14208.197;42896 B14208.218;44593 B14208.198;44049 B14208.248;44083 B14208.199;44392 B14208.219;44464 B14208.200;44395 B14208.230;44467 B14208.201;44627 B14208.281;44671 B14208.280;44395 B14208.235;44467 B14208.203;44627 B14208.278;44671 B14208.276;44631 B14208.279;44675 B14208.277;44712 B14208.222;44758 B14208.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-601979) 33554432, degreeTerms% "03666 1;03667 -1;12216 -1;14120 -1;14162 -1;15275 -1;14312 -1;15310 -1;15348 -1;15718 -1;14366 -1;15524 -1;15586 -1;15824 -1;15674 -1;15844 -1;15862 -1;15897 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03667 B14208.142;12216 B14208.172;14120 B14208.163;14162 B14208.170;15275 B14208.164;14312 B14208.173;15310 B14208.247;15348 B14208.171;15718 B14208.274;14366 B14208.151;15524 B14208.152;15586 B14208.153;15824 B14208.154;15674 B14208.155;15844 B14208.246;15862 B14208.157;15897 B14208.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-48447) 8388608, degreeTerms% "03666 1;03681 -1;09371 -1;14120 -1;11619 -1;15275 -1;11644 -1;15310 -1;11913 -1;15718 -1;14059 -1;15524 -1;15266 -1;15824 -1;15296 -1;15844 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03681 B14208.142;09371 B14208.159;11619 B14208.160;11644 B14208.161;11913 B14208.275;14059 B14208.144;15266 B14208.146;15296 B14208.245;15710 B14208.150;14120 B14208.163;15275 B14208.164;15310 B14208.247;15718 B14208.274;15524 B14208.152;15824 B14208.154;15844 B14208.246;15897 B14208.158"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-117081) 67108864, degreeTerms% "03666 1;03676 -1;09390 -1;14162 -1;11619 -1;15275 -1;11675 -1;15348 -1;11913 -1;15718 -1;14131 -1;15586 -1;15266 -1;15824 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03676 B14208.142;09390 B14208.168;11619 B14208.160;11675 B14208.169;11913 B14208.275;14131 B14208.145;15266 B14208.146;15339 B14208.149;15710 B14208.150;14162 B14208.170;15275 B14208.164;15348 B14208.171;15718 B14208.274;15586 B14208.153;15824 B14208.154;15862 B14208.157;15897 B14208.158"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14384
end
