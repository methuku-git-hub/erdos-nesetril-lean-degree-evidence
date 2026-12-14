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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16896
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P027
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-846497) 67108864, degreeTerms% "14766 1;14768 -1;30572 -1;33623 -1;37387 -1;41299 -1;34047 -1;36484 -1;41948 -1;42604 -1;39211 -1;45183 -1;41706 -1;45830 -1;45426 -1;45911 -1;46431 -1;46698 -1;37630 -1;42173 -1;42200 -1;46496 -1;42464 -1;43160 -1;46618 -1;46920 -1;42472 -1;46606 -1;43177 -1;46932 -1;47360 -1;47407 -1;47422 -1;47487 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14768 B16896.165;30572 B16896.157;33623 B16896.117;37387 B16896.158;41299 B16896.118;34047 B16896.145;36484 B16896.119;41948 B16896.181;42604 B16896.120;39211 B16896.159;45183 B16896.121;41706 B16896.160;45830 B16896.122;45426 B16896.178;45911 B16896.123;46431 B16896.148;46698 B16896.124;37630 B16896.177;42173 B16896.133;42200 B16896.162;46496 B16896.134;42464 B16896.153;43160 B16896.135;46618 B16896.182;46920 B16896.136;42472 B16896.163;46606 B16896.188;43177 B16896.164;46932 B16896.138;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14766 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-511701) 67108864, degreeTerms% "14766 1;14767 -1;30545 -1;37343 -1;33643 -1;41330 -1;39198 -1;41675 -1;45231 -1;45858 -1;34032 -1;41930 -1;36495 -1;42628 -1;45417 -1;46405 -1;45930 -1;46734 -1;37630 -1;42173 -1;42200 -1;46496 -1;42464 -1;43160 -1;46618 -1;46920 -1;42472 -1;46606 -1;43177 -1;46932 -1;47360 -1;47407 -1;47422 -1;47487 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14767 B16896.165;30545 B16896.173;37343 B16896.125;33643 B16896.168;41330 B16896.126;39198 B16896.149;41675 B16896.127;45231 B16896.150;45858 B16896.128;34032 B16896.172;41930 B16896.187;36495 B16896.169;42628 B16896.130;45417 B16896.151;46405 B16896.185;45930 B16896.152;46734 B16896.132;37630 B16896.177;42173 B16896.133;42200 B16896.162;46496 B16896.134;42464 B16896.153;43160 B16896.135;46618 B16896.182;46920 B16896.136;42472 B16896.163;46606 B16896.188;43177 B16896.164;46932 B16896.138;47360 B16896.195;47407 B16896.139;47422 B16896.156;47487 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-614225) 33554432, degreeTerms% "14773 1;14779 -1;26336 -1;30041 -1;30099 -1;36300 -1;33446 -1;36323 -1;41364 -1;42523 -1;33620 -1;41296 -1;36488 -1;42609 -1;45176 -1;45831 -1;45914 -1;46701 -1;37348 -1;41333 -1;41682 -1;45857 -1;41926 -1;42623 -1;46401 -1;46731 -1;42171 -1;46494 -1;43164 -1;46923 -1;46601 -1;46928 -1;47410 -1;47488 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14779 B16896.165;26336 B16896.109;30041 B16896.110;30099 B16896.111;36300 B16896.112;33446 B16896.113;36323 B16896.114;41364 B16896.184;42523 B16896.116;33620 B16896.117;41296 B16896.118;36488 B16896.119;42609 B16896.120;45176 B16896.121;45831 B16896.122;45914 B16896.123;46701 B16896.124;37348 B16896.125;41333 B16896.126;41682 B16896.127;45857 B16896.128;41926 B16896.187;42623 B16896.130;46401 B16896.185;46731 B16896.132;42171 B16896.133;46494 B16896.134;43164 B16896.135;46923 B16896.136;46601 B16896.188;46928 B16896.138;47410 B16896.139;47488 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-303877) 16777216, degreeTerms% "14773 1;14778 -1;26365 -1;30041 -1;33511 -1;36300 -1;30119 -1;36323 -1;41387 -1;42523 -1;37375 -1;41296 -1;41971 -1;42609 -1;41693 -1;45831 -1;46433 -1;46701 -1;33653 -1;41333 -1;45258 -1;45857 -1;36492 -1;42623 -1;45927 -1;46731 -1;42211 -1;46494 -1;46652 -1;46923 -1;43167 -1;46928 -1;47421 -1;47488 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14778 B16896.165;26365 B16896.166;30041 B16896.110;33511 B16896.142;36300 B16896.112;30119 B16896.167;36323 B16896.114;41387 B16896.144;42523 B16896.116;37375 B16896.158;41296 B16896.118;41971 B16896.146;42609 B16896.120;41693 B16896.160;45831 B16896.122;46433 B16896.148;46701 B16896.124;33653 B16896.168;41333 B16896.126;45258 B16896.150;45857 B16896.128;36492 B16896.169;42623 B16896.130;45927 B16896.152;46731 B16896.132;42211 B16896.162;46494 B16896.134;46652 B16896.154;46923 B16896.136;43167 B16896.164;46928 B16896.138;47421 B16896.156;47488 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-476689) 33554432, degreeTerms% "14773 1;14777 -1;27107 -1;30099 -1;33511 -1;36300 -1;38919 -1;41364 -1;41387 -1;42523 -1;34087 -1;36488 -1;41971 -1;42609 -1;45435 -1;45914 -1;46433 -1;46701 -1;39263 -1;41682 -1;45258 -1;45857 -1;45410 -1;46401 -1;45927 -1;46731 -1;42486 -1;43164 -1;46652 -1;46923 -1;47357 -1;47410 -1;47421 -1;47488 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14777 B16896.165;27107 B16896.141;30099 B16896.111;33511 B16896.142;36300 B16896.112;38919 B16896.170;41364 B16896.184;41387 B16896.144;42523 B16896.116;34087 B16896.145;36488 B16896.119;41971 B16896.146;42609 B16896.120;45435 B16896.178;45914 B16896.123;46433 B16896.148;46701 B16896.124;39263 B16896.149;41682 B16896.127;45258 B16896.150;45857 B16896.128;45410 B16896.151;46401 B16896.185;45927 B16896.152;46731 B16896.132;42486 B16896.174;43164 B16896.135;46652 B16896.154;46923 B16896.136;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-636033) 67108864, degreeTerms% "14773 1;14776 -1;27054 -1;33446 -1;30119 -1;36323 -1;38919 -1;41364 -1;41387 -1;42523 -1;39190 -1;45176 -1;41693 -1;45831 -1;45435 -1;45914 -1;46433 -1;46701 -1;34027 -1;41926 -1;36492 -1;42623 -1;45410 -1;46401 -1;45927 -1;46731 -1;42455 -1;46601 -1;43167 -1;46928 -1;47357 -1;47410 -1;47421 -1;47488 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14776 B16896.165;27054 B16896.171;33446 B16896.113;30119 B16896.167;36323 B16896.114;38919 B16896.170;41364 B16896.184;41387 B16896.144;42523 B16896.116;39190 B16896.159;45176 B16896.121;41693 B16896.160;45831 B16896.122;45435 B16896.178;45914 B16896.123;46433 B16896.148;46701 B16896.124;34027 B16896.172;41926 B16896.187;36492 B16896.169;42623 B16896.130;45410 B16896.151;46401 B16896.185;45927 B16896.152;46731 B16896.132;42455 B16896.163;46601 B16896.188;43167 B16896.164;46928 B16896.138;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-73689) 4194304, degreeTerms% "14773 1;14775 -1;30544 -1;33620 -1;37375 -1;41296 -1;34087 -1;36488 -1;41971 -1;42609 -1;39190 -1;45176 -1;41693 -1;45831 -1;45435 -1;45914 -1;46433 -1;46701 -1;37629 -1;42171 -1;42211 -1;46494 -1;42486 -1;43164 -1;46652 -1;46923 -1;42455 -1;46601 -1;43167 -1;46928 -1;47357 -1;47410 -1;47421 -1;47488 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14775 B16896.165;30544 B16896.157;33620 B16896.117;37375 B16896.158;41296 B16896.118;34087 B16896.145;36488 B16896.119;41971 B16896.146;42609 B16896.120;39190 B16896.159;45176 B16896.121;41693 B16896.160;45831 B16896.122;45435 B16896.178;45914 B16896.123;46433 B16896.148;46701 B16896.124;37629 B16896.161;42171 B16896.133;42211 B16896.162;46494 B16896.134;42486 B16896.174;43164 B16896.135;46652 B16896.154;46923 B16896.136;42455 B16896.163;46601 B16896.188;43167 B16896.164;46928 B16896.138;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14773 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-242549) 16777216, degreeTerms% "14773 1;14774 -1;30576 -1;37348 -1;33653 -1;41333 -1;39263 -1;41682 -1;45258 -1;45857 -1;34027 -1;41926 -1;36492 -1;42623 -1;45410 -1;46401 -1;45927 -1;46731 -1;37629 -1;42171 -1;42211 -1;46494 -1;42486 -1;43164 -1;46652 -1;46923 -1;42455 -1;46601 -1;43167 -1;46928 -1;47357 -1;47410 -1;47421 -1;47488 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14774 B16896.165;30576 B16896.173;37348 B16896.125;33653 B16896.168;41333 B16896.126;39263 B16896.149;41682 B16896.127;45258 B16896.150;45857 B16896.128;34027 B16896.172;41926 B16896.187;36492 B16896.169;42623 B16896.130;45410 B16896.151;46401 B16896.185;45927 B16896.152;46731 B16896.132;37629 B16896.161;42171 B16896.133;42211 B16896.162;46494 B16896.134;42486 B16896.174;43164 B16896.135;46652 B16896.154;46923 B16896.136;42455 B16896.163;46601 B16896.188;43167 B16896.164;46928 B16896.138;47357 B16896.194;47410 B16896.139;47421 B16896.156;47488 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-896475) 33554432, degreeTerms% "14780 1;14786 -1;26337 -1;30042 -1;30079 -1;36301 -1;33473 -1;36330 -1;41368 -1;42535 -1;33584 -1;41277 -1;36454 -1;42574 -1;45184 -1;45833 -1;45895 -1;46702 -1;37349 -1;41334 -1;41650 -1;45868 -1;41959 -1;42659 -1;46420 -1;46752 -1;42132 -1;46451 -1;43128 -1;46884 -1;46656 -1;46958 -1;47389 -1;47489 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14786 B16896.165;26337 B16896.109;30042 B16896.110;30079 B16896.111;36301 B16896.112;33473 B16896.113;36330 B16896.114;41368 B16896.115;42535 B16896.116;33584 B16896.117;41277 B16896.118;36454 B16896.119;42574 B16896.120;45184 B16896.121;45833 B16896.122;45895 B16896.123;46702 B16896.124;37349 B16896.125;41334 B16896.126;41650 B16896.127;45868 B16896.128;41959 B16896.187;42659 B16896.130;46420 B16896.131;46752 B16896.132;42132 B16896.133;46451 B16896.134;43128 B16896.135;46884 B16896.136;46656 B16896.188;46958 B16896.138;47389 B16896.139;47489 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-504311) 33554432, degreeTerms% "14780 1;14785 -1;26372 -1;30042 -1;33512 -1;36301 -1;30142 -1;36330 -1;41402 -1;42535 -1;37366 -1;41277 -1;41966 -1;42574 -1;41718 -1;45833 -1;46435 -1;46702 -1;33661 -1;41334 -1;45259 -1;45868 -1;36514 -1;42659 -1;45949 -1;46752 -1;42213 -1;46451 -1;46629 -1;46884 -1;43191 -1;46958 -1;47428 -1;47489 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14785 B16896.165;26372 B16896.166;30042 B16896.110;33512 B16896.142;36301 B16896.112;30142 B16896.167;36330 B16896.114;41402 B16896.144;42535 B16896.116;37366 B16896.158;41277 B16896.118;41966 B16896.146;42574 B16896.120;41718 B16896.160;45833 B16896.122;46435 B16896.148;46702 B16896.124;33661 B16896.168;41334 B16896.126;45259 B16896.150;45868 B16896.128;36514 B16896.169;42659 B16896.130;45949 B16896.152;46752 B16896.132;42213 B16896.162;46451 B16896.134;46629 B16896.154;46884 B16896.136;43191 B16896.164;46958 B16896.138;47428 B16896.189;47489 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1564693) 67108864, degreeTerms% "14780 1;14784 -1;27097 -1;30079 -1;33512 -1;36301 -1;38948 -1;41368 -1;41402 -1;42535 -1;34068 -1;36454 -1;41966 -1;42574 -1;45440 -1;45895 -1;46435 -1;46702 -1;39252 -1;41650 -1;45259 -1;45868 -1;45454 -1;46420 -1;45949 -1;46752 -1;42454 -1;43128 -1;46629 -1;46884 -1;47354 -1;47389 -1;47428 -1;47489 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14784 B16896.165;27097 B16896.141;30079 B16896.111;33512 B16896.142;36301 B16896.112;38948 B16896.143;41368 B16896.115;41402 B16896.144;42535 B16896.116;34068 B16896.145;36454 B16896.119;41966 B16896.146;42574 B16896.120;45440 B16896.147;45895 B16896.123;46435 B16896.148;46702 B16896.124;39252 B16896.149;41650 B16896.127;45259 B16896.150;45868 B16896.128;45454 B16896.151;46420 B16896.131;45949 B16896.152;46752 B16896.132;42454 B16896.174;43128 B16896.135;46629 B16896.154;46884 B16896.136;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1156793) 67108864, degreeTerms% "14780 1;14783 -1;27115 -1;33473 -1;30142 -1;36330 -1;38948 -1;41368 -1;41402 -1;42535 -1;39239 -1;45184 -1;41718 -1;45833 -1;45440 -1;45895 -1;46435 -1;46702 -1;34103 -1;41959 -1;36514 -1;42659 -1;45454 -1;46420 -1;45949 -1;46752 -1;42497 -1;46656 -1;43191 -1;46958 -1;47354 -1;47389 -1;47428 -1;47489 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14783 B16896.165;27115 B16896.171;33473 B16896.113;30142 B16896.167;36330 B16896.114;38948 B16896.143;41368 B16896.115;41402 B16896.144;42535 B16896.116;39239 B16896.159;45184 B16896.121;41718 B16896.160;45833 B16896.122;45440 B16896.147;45895 B16896.123;46435 B16896.148;46702 B16896.124;34103 B16896.172;41959 B16896.187;36514 B16896.169;42659 B16896.130;45454 B16896.151;46420 B16896.131;45949 B16896.152;46752 B16896.132;42497 B16896.176;46656 B16896.188;43191 B16896.164;46958 B16896.138;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-825023) 67108864, degreeTerms% "14780 1;14782 -1;30519 -1;33584 -1;37366 -1;41277 -1;34068 -1;36454 -1;41966 -1;42574 -1;39239 -1;45184 -1;41718 -1;45833 -1;45440 -1;45895 -1;46435 -1;46702 -1;37602 -1;42132 -1;42213 -1;46451 -1;42454 -1;43128 -1;46629 -1;46884 -1;42497 -1;46656 -1;43191 -1;46958 -1;47354 -1;47389 -1;47428 -1;47489 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14782 B16896.165;30519 B16896.157;33584 B16896.117;37366 B16896.158;41277 B16896.118;34068 B16896.145;36454 B16896.119;41966 B16896.146;42574 B16896.120;39239 B16896.159;45184 B16896.121;41718 B16896.160;45833 B16896.122;45440 B16896.147;45895 B16896.123;46435 B16896.148;46702 B16896.124;37602 B16896.161;42132 B16896.133;42213 B16896.162;46451 B16896.134;42454 B16896.174;43128 B16896.135;46629 B16896.154;46884 B16896.136;42497 B16896.176;46656 B16896.188;43191 B16896.164;46958 B16896.138;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14780 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1281875) 67108864, degreeTerms% "14780 1;14781 -1;30584 -1;37349 -1;33661 -1;41334 -1;39252 -1;41650 -1;45259 -1;45868 -1;34103 -1;41959 -1;36514 -1;42659 -1;45454 -1;46420 -1;45949 -1;46752 -1;37602 -1;42132 -1;42213 -1;46451 -1;42454 -1;43128 -1;46629 -1;46884 -1;42497 -1;46656 -1;43191 -1;46958 -1;47354 -1;47389 -1;47428 -1;47489 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14781 B16896.165;30584 B16896.173;37349 B16896.125;33661 B16896.168;41334 B16896.126;39252 B16896.149;41650 B16896.127;45259 B16896.150;45868 B16896.128;34103 B16896.172;41959 B16896.187;36514 B16896.169;42659 B16896.130;45454 B16896.151;46420 B16896.131;45949 B16896.152;46752 B16896.132;37602 B16896.161;42132 B16896.133;42213 B16896.162;46451 B16896.134;42454 B16896.174;43128 B16896.135;46629 B16896.154;46884 B16896.136;42497 B16896.176;46656 B16896.188;43191 B16896.164;46958 B16896.138;47354 B16896.196;47389 B16896.139;47428 B16896.189;47489 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1321) 16777216, degreeTerms% "14787 1;14793 -1;26338 -1;30043 -1;30081 -1;36302 -1;33464 -1;36326 -1;41369 -1;42536 -1;33586 -1;41279 -1;36456 -1;42577 -1;45186 -1;45835 -1;45897 -1;46703 -1;37319 -1;41321 -1;41638 -1;45862 -1;41952 -1;42652 -1;46410 -1;46745 -1;42133 -1;46453 -1;43129 -1;46886 -1;46641 -1;46951 -1;47391 -1;47490 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14793 B16896.165;26338 B16896.109;30043 B16896.110;30081 B16896.111;36302 B16896.112;33464 B16896.113;36326 B16896.114;41369 B16896.184;42536 B16896.116;33586 B16896.117;41279 B16896.118;36456 B16896.119;42577 B16896.120;45186 B16896.121;45835 B16896.122;45897 B16896.123;46703 B16896.124;37319 B16896.125;41321 B16896.126;41638 B16896.127;45862 B16896.128;41952 B16896.187;42652 B16896.130;46410 B16896.185;46745 B16896.132;42133 B16896.133;46453 B16896.134;43129 B16896.135;46886 B16896.136;46641 B16896.188;46951 B16896.138;47391 B16896.139;47490 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-916697) 67108864, degreeTerms% "14787 1;14792 -1;26368 -1;30043 -1;33513 -1;36302 -1;30140 -1;36326 -1;41399 -1;42536 -1;37370 -1;41279 -1;41968 -1;42577 -1;41720 -1;45835 -1;46436 -1;46703 -1;33640 -1;41321 -1;45250 -1;45862 -1;36510 -1;42652 -1;45946 -1;46745 -1;42191 -1;46453 -1;46631 -1;46886 -1;43187 -1;46951 -1;47424 -1;47490 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14792 B16896.165;26368 B16896.166;30043 B16896.110;33513 B16896.142;36302 B16896.112;30140 B16896.167;36326 B16896.114;41399 B16896.144;42536 B16896.116;37370 B16896.158;41279 B16896.118;41968 B16896.146;42577 B16896.120;41720 B16896.160;45835 B16896.122;46436 B16896.148;46703 B16896.124;33640 B16896.168;41321 B16896.126;45250 B16896.150;45862 B16896.128;36510 B16896.169;42652 B16896.130;45946 B16896.152;46745 B16896.132;42191 B16896.162;46453 B16896.134;46631 B16896.154;46886 B16896.136;43187 B16896.164;46951 B16896.138;47424 B16896.189;47490 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-55321) 33554432, degreeTerms% "14787 1;14791 -1;27099 -1;30081 -1;33513 -1;36302 -1;38949 -1;41369 -1;41399 -1;42536 -1;34073 -1;36456 -1;41968 -1;42577 -1;45442 -1;45897 -1;46436 -1;46703 -1;39234 -1;41638 -1;45250 -1;45862 -1;45449 -1;46410 -1;45946 -1;46745 -1;42462 -1;43129 -1;46631 -1;46886 -1;47356 -1;47391 -1;47424 -1;47490 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14791 B16896.165;27099 B16896.141;30081 B16896.111;33513 B16896.142;36302 B16896.112;38949 B16896.143;41369 B16896.184;41399 B16896.144;42536 B16896.116;34073 B16896.145;36456 B16896.119;41968 B16896.146;42577 B16896.120;45442 B16896.147;45897 B16896.123;46436 B16896.148;46703 B16896.124;39234 B16896.149;41638 B16896.127;45250 B16896.150;45862 B16896.128;45449 B16896.179;46410 B16896.185;45946 B16896.152;46745 B16896.132;42462 B16896.174;43129 B16896.135;46631 B16896.154;46886 B16896.136;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-52973) 4194304, degreeTerms% "14787 1;14790 -1;27113 -1;33464 -1;30140 -1;36326 -1;38949 -1;41369 -1;41399 -1;42536 -1;39244 -1;45186 -1;41720 -1;45835 -1;45442 -1;45897 -1;46436 -1;46703 -1;34082 -1;41952 -1;36510 -1;42652 -1;45449 -1;46410 -1;45946 -1;46745 -1;42474 -1;46641 -1;43187 -1;46951 -1;47356 -1;47391 -1;47424 -1;47490 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14790 B16896.165;27113 B16896.171;33464 B16896.113;30140 B16896.167;36326 B16896.114;38949 B16896.143;41369 B16896.184;41399 B16896.144;42536 B16896.116;39244 B16896.159;45186 B16896.121;41720 B16896.160;45835 B16896.122;45442 B16896.147;45897 B16896.123;46436 B16896.148;46703 B16896.124;34082 B16896.172;41952 B16896.187;36510 B16896.169;42652 B16896.130;45449 B16896.179;46410 B16896.185;45946 B16896.152;46745 B16896.132;42474 B16896.176;46641 B16896.188;43187 B16896.164;46951 B16896.138;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-84787) 16777216, degreeTerms% "14787 1;14789 -1;30524 -1;33586 -1;37370 -1;41279 -1;34073 -1;36456 -1;41968 -1;42577 -1;39244 -1;45186 -1;41720 -1;45835 -1;45442 -1;45897 -1;46436 -1;46703 -1;37606 -1;42133 -1;42191 -1;46453 -1;42462 -1;43129 -1;46631 -1;46886 -1;42474 -1;46641 -1;43187 -1;46951 -1;47356 -1;47391 -1;47424 -1;47490 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14789 B16896.165;30524 B16896.157;33586 B16896.117;37370 B16896.158;41279 B16896.118;34073 B16896.145;36456 B16896.119;41968 B16896.146;42577 B16896.120;39244 B16896.159;45186 B16896.121;41720 B16896.160;45835 B16896.122;45442 B16896.147;45897 B16896.123;46436 B16896.148;46703 B16896.124;37606 B16896.161;42133 B16896.133;42191 B16896.162;46453 B16896.134;42462 B16896.174;43129 B16896.135;46631 B16896.154;46886 B16896.136;42474 B16896.176;46641 B16896.188;43187 B16896.164;46951 B16896.138;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14787 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-116671) 8388608, degreeTerms% "14787 1;14788 -1;30539 -1;37319 -1;33640 -1;41321 -1;39234 -1;41638 -1;45250 -1;45862 -1;34082 -1;41952 -1;36510 -1;42652 -1;45449 -1;46410 -1;45946 -1;46745 -1;37606 -1;42133 -1;42191 -1;46453 -1;42462 -1;43129 -1;46631 -1;46886 -1;42474 -1;46641 -1;43187 -1;46951 -1;47356 -1;47391 -1;47424 -1;47490 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14788 B16896.165;30539 B16896.173;37319 B16896.125;33640 B16896.168;41321 B16896.126;39234 B16896.149;41638 B16896.127;45250 B16896.150;45862 B16896.128;34082 B16896.172;41952 B16896.187;36510 B16896.169;42652 B16896.130;45449 B16896.179;46410 B16896.185;45946 B16896.152;46745 B16896.132;37606 B16896.161;42133 B16896.133;42191 B16896.162;46453 B16896.134;42462 B16896.174;43129 B16896.135;46631 B16896.154;46886 B16896.136;42474 B16896.176;46641 B16896.188;43187 B16896.164;46951 B16896.138;47356 B16896.175;47391 B16896.139;47424 B16896.189;47490 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-136043) 16777216, degreeTerms% "14794 1;14800 -1;26341 -1;30045 -1;30087 -1;36304 -1;33480 -1;36313 -1;41372 -1;42537 -1;33589 -1;41281 -1;36461 -1;42582 -1;45191 -1;45837 -1;45901 -1;46706 -1;37355 -1;41304 -1;41660 -1;45848 -1;41965 -1;42617 -1;46423 -1;46718 -1;42137 -1;46456 -1;43135 -1;46891 -1;46649 -1;46917 -1;47398 -1;47491 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14800 B16896.165;26341 B16896.109;30045 B16896.110;30087 B16896.111;36304 B16896.112;33480 B16896.113;36313 B16896.114;41372 B16896.115;42537 B16896.116;33589 B16896.117;41281 B16896.118;36461 B16896.119;42582 B16896.120;45191 B16896.121;45837 B16896.122;45901 B16896.123;46706 B16896.124;37355 B16896.125;41304 B16896.126;41660 B16896.127;45848 B16896.128;41965 B16896.187;42617 B16896.130;46423 B16896.131;46718 B16896.132;42137 B16896.133;46456 B16896.134;43135 B16896.135;46891 B16896.136;46649 B16896.137;46917 B16896.138;47398 B16896.139;47491 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-441361) 33554432, degreeTerms% "14794 1;14799 -1;26350 -1;30045 -1;33470 -1;36304 -1;30107 -1;36313 -1;41383 -1;42537 -1;37321 -1;41281 -1;41954 -1;42582 -1;41646 -1;45837 -1;46415 -1;46706 -1;33616 -1;41304 -1;45215 -1;45848 -1;36480 -1;42617 -1;45922 -1;46718 -1;42153 -1;46456 -1;46630 -1;46891 -1;43146 -1;46917 -1;47417 -1;47491 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14799 B16896.165;26350 B16896.166;30045 B16896.110;33470 B16896.142;36304 B16896.112;30107 B16896.167;36313 B16896.114;41383 B16896.190;42537 B16896.116;37321 B16896.158;41281 B16896.118;41954 B16896.181;42582 B16896.120;41646 B16896.160;45837 B16896.122;46415 B16896.191;46706 B16896.124;33616 B16896.168;41304 B16896.126;45215 B16896.150;45848 B16896.128;36480 B16896.169;42617 B16896.130;45922 B16896.152;46718 B16896.132;42153 B16896.162;46456 B16896.134;46630 B16896.182;46891 B16896.136;43146 B16896.164;46917 B16896.138;47417 B16896.156;47491 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-54831) 67108864, degreeTerms% "14794 1;14798 -1;27100 -1;30087 -1;33470 -1;36304 -1;38950 -1;41372 -1;41383 -1;42537 -1;34069 -1;36461 -1;41954 -1;42582 -1;45441 -1;45901 -1;46415 -1;46706 -1;39255 -1;41660 -1;45215 -1;45848 -1;45451 -1;46423 -1;45922 -1;46718 -1;42455 -1;43135 -1;46630 -1;46891 -1;47357 -1;47398 -1;47417 -1;47491 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14798 B16896.165;27100 B16896.141;30087 B16896.111;33470 B16896.142;36304 B16896.112;38950 B16896.143;41372 B16896.115;41383 B16896.190;42537 B16896.116;34069 B16896.145;36461 B16896.119;41954 B16896.181;42582 B16896.120;45441 B16896.178;45901 B16896.123;46415 B16896.191;46706 B16896.124;39255 B16896.149;41660 B16896.127;45215 B16896.150;45848 B16896.128;45451 B16896.151;46423 B16896.131;45922 B16896.152;46718 B16896.132;42455 B16896.174;43135 B16896.135;46630 B16896.182;46891 B16896.136;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1006159) 67108864, degreeTerms% "14794 1;14797 -1;27110 -1;33480 -1;30107 -1;36313 -1;38950 -1;41372 -1;41383 -1;42537 -1;39232 -1;45191 -1;41646 -1;45837 -1;45441 -1;45901 -1;46415 -1;46706 -1;34100 -1;41965 -1;36480 -1;42617 -1;45451 -1;46423 -1;45922 -1;46718 -1;42495 -1;46649 -1;43146 -1;46917 -1;47357 -1;47398 -1;47417 -1;47491 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14797 B16896.165;27110 B16896.171;33480 B16896.113;30107 B16896.167;36313 B16896.114;38950 B16896.143;41372 B16896.115;41383 B16896.190;42537 B16896.116;39232 B16896.159;45191 B16896.121;41646 B16896.160;45837 B16896.122;45441 B16896.178;45901 B16896.123;46415 B16896.191;46706 B16896.124;34100 B16896.172;41965 B16896.187;36480 B16896.169;42617 B16896.130;45451 B16896.151;46423 B16896.131;45922 B16896.152;46718 B16896.132;42495 B16896.176;46649 B16896.137;43146 B16896.164;46917 B16896.138;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (652407) 67108864, degreeTerms% "14794 1;14796 -1;30520 -1;33589 -1;37321 -1;41281 -1;34069 -1;36461 -1;41954 -1;42582 -1;39232 -1;45191 -1;41646 -1;45837 -1;45441 -1;45901 -1;46415 -1;46706 -1;37603 -1;42137 -1;42153 -1;46456 -1;42455 -1;43135 -1;46630 -1;46891 -1;42495 -1;46649 -1;43146 -1;46917 -1;47357 -1;47398 -1;47417 -1;47491 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14796 B16896.165;30520 B16896.157;33589 B16896.117;37321 B16896.158;41281 B16896.118;34069 B16896.145;36461 B16896.119;41954 B16896.181;42582 B16896.120;39232 B16896.159;45191 B16896.121;41646 B16896.160;45837 B16896.122;45441 B16896.178;45901 B16896.123;46415 B16896.191;46706 B16896.124;37603 B16896.161;42137 B16896.133;42153 B16896.162;46456 B16896.134;42455 B16896.174;43135 B16896.135;46630 B16896.182;46891 B16896.136;42495 B16896.176;46649 B16896.137;43146 B16896.164;46917 B16896.138;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14794 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-147895) 67108864, degreeTerms% "14794 1;14795 -1;30569 -1;37355 -1;33616 -1;41304 -1;39255 -1;41660 -1;45215 -1;45848 -1;34100 -1;41965 -1;36480 -1;42617 -1;45451 -1;46423 -1;45922 -1;46718 -1;37603 -1;42137 -1;42153 -1;46456 -1;42455 -1;43135 -1;46630 -1;46891 -1;42495 -1;46649 -1;43146 -1;46917 -1;47357 -1;47398 -1;47417 -1;47491 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14795 B16896.165;30569 B16896.173;37355 B16896.125;33616 B16896.168;41304 B16896.126;39255 B16896.149;41660 B16896.127;45215 B16896.150;45848 B16896.128;34100 B16896.172;41965 B16896.187;36480 B16896.169;42617 B16896.130;45451 B16896.151;46423 B16896.131;45922 B16896.152;46718 B16896.132;37603 B16896.161;42137 B16896.133;42153 B16896.162;46456 B16896.134;42455 B16896.174;43135 B16896.135;46630 B16896.182;46891 B16896.136;42495 B16896.176;46649 B16896.137;43146 B16896.164;46917 B16896.138;47357 B16896.196;47398 B16896.139;47417 B16896.156;47491 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-93229) 67108864, degreeTerms% "14801 1;14804 -1;26342 -1;30046 -1;30088 -1;36305 -2;33479 -1;41373 -1;42538 -1;33595 -1;41283 -2;36463 -1;42584 -2;45194 -1;45839 -2;45902 -1;46707 -2;37351 -1;41658 -1;41961 -1;46422 -1;42141 -1;46462 -1;43137 -1;46894 -2;46633 -1;47399 -1;47492 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14804 B16896.108;26342 B16896.109;30046 B16896.110;30088 B16896.111;36305 B16896.112;33479 B16896.113;36305 B16896.114;41373 B16896.115;42538 B16896.116;33595 B16896.117;41283 B16896.118;36463 B16896.119;42584 B16896.120;45194 B16896.121;45839 B16896.122;45902 B16896.123;46707 B16896.124;37351 B16896.125;41283 B16896.126;41658 B16896.127;45839 B16896.128;41961 B16896.187;42584 B16896.130;46422 B16896.131;46707 B16896.132;42141 B16896.133;46462 B16896.134;43137 B16896.135;46894 B16896.136;46633 B16896.188;46894 B16896.138;47399 B16896.139;47492 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-93229) 67108864, degreeTerms% "14801 1;14804 -1;26342 -1;30046 -1;33479 -1;36305 -2;30088 -1;41373 -1;42538 -1;37351 -1;41283 -2;41961 -1;42584 -2;41658 -1;45839 -2;46422 -1;46707 -2;33595 -1;45194 -1;36463 -1;45902 -1;42141 -1;46462 -1;46633 -1;46894 -2;43137 -1;47399 -1;47492 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14804 B16896.108;26342 B16896.109;30046 B16896.110;30088 B16896.111;36305 B16896.112;33479 B16896.113;36305 B16896.114;41373 B16896.115;42538 B16896.116;33595 B16896.117;41283 B16896.118;36463 B16896.119;42584 B16896.120;45194 B16896.121;45839 B16896.122;45902 B16896.123;46707 B16896.124;37351 B16896.125;41283 B16896.126;41658 B16896.127;45839 B16896.128;41961 B16896.187;42584 B16896.130;46422 B16896.131;46707 B16896.132;42141 B16896.133;46462 B16896.134;43137 B16896.135;46894 B16896.136;46633 B16896.188;46894 B16896.138;47399 B16896.139;47492 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (101161) 33554432, degreeTerms% "14801 1;14803 -1;27101 -1;30088 -1;33479 -1;36305 -1;38951 -1;41373 -2;42538 -1;34075 -1;36463 -1;41961 -1;42584 -1;45443 -2;45902 -2;46422 -2;46707 -2;39241 -1;41658 -1;45194 -1;45839 -1;42463 -1;43137 -1;46633 -1;46894 -1;47361 -1;47399 -2;47492 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14803 B16896.108;27101 B16896.141;30088 B16896.111;33479 B16896.142;36305 B16896.112;38951 B16896.143;41373 B16896.115;41373 B16896.144;42538 B16896.116;34075 B16896.145;36463 B16896.119;41961 B16896.181;42584 B16896.120;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B16896.124;39241 B16896.149;41658 B16896.127;45194 B16896.150;45839 B16896.128;45443 B16896.151;46422 B16896.131;45902 B16896.152;46707 B16896.132;42463 B16896.174;43137 B16896.135;46633 B16896.182;46894 B16896.136;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (101161) 33554432, degreeTerms% "14801 1;14803 -1;27101 -1;33479 -1;30088 -1;36305 -1;38951 -1;41373 -2;42538 -1;39241 -1;45194 -1;41658 -1;45839 -1;45443 -2;45902 -2;46422 -2;46707 -2;34075 -1;41961 -1;36463 -1;42584 -1;42463 -1;46633 -1;43137 -1;46894 -1;47361 -1;47399 -2;47492 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14803 B16896.108;27101 B16896.141;30088 B16896.111;33479 B16896.142;36305 B16896.112;38951 B16896.143;41373 B16896.115;41373 B16896.144;42538 B16896.116;34075 B16896.145;36463 B16896.119;41961 B16896.181;42584 B16896.120;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B16896.124;39241 B16896.149;41658 B16896.127;45194 B16896.150;45839 B16896.128;45443 B16896.151;46422 B16896.131;45902 B16896.152;46707 B16896.132;42463 B16896.174;43137 B16896.135;46633 B16896.182;46894 B16896.136;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (379635) 67108864, degreeTerms% "14801 1;14802 -1;30529 -1;33595 -1;37351 -1;41283 -1;34075 -1;36463 -1;41961 -1;42584 -1;39241 -1;45194 -1;41658 -1;45839 -1;45443 -1;45902 -1;46422 -1;46707 -1;37608 -1;42141 -2;46462 -1;42463 -2;43137 -2;46633 -2;46894 -2;47361 -1;47399 -2;47492 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14802 B16896.108;30529 B16896.157;33595 B16896.117;37351 B16896.158;41283 B16896.118;34075 B16896.145;36463 B16896.119;41961 B16896.181;42584 B16896.120;39241 B16896.159;45194 B16896.121;41658 B16896.160;45839 B16896.122;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B16896.124;37608 B16896.161;42141 B16896.133;42141 B16896.162;46462 B16896.134;42463 B16896.174;43137 B16896.135;46633 B16896.182;46894 B16896.136;42463 B16896.176;46633 B16896.188;43137 B16896.164;46894 B16896.138;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14801 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (379635) 67108864, degreeTerms% "14801 1;14802 -1;30529 -1;37351 -1;33595 -1;41283 -1;39241 -1;41658 -1;45194 -1;45839 -1;34075 -1;41961 -1;36463 -1;42584 -1;45443 -1;46422 -1;45902 -1;46707 -1;37608 -1;42141 -2;46462 -1;42463 -2;43137 -2;46633 -2;46894 -2;47361 -1;47399 -2;47492 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14802 B16896.108;30529 B16896.157;33595 B16896.117;37351 B16896.158;41283 B16896.118;34075 B16896.145;36463 B16896.119;41961 B16896.181;42584 B16896.120;39241 B16896.159;45194 B16896.121;41658 B16896.160;45839 B16896.122;45443 B16896.147;45902 B16896.123;46422 B16896.148;46707 B16896.124;37608 B16896.161;42141 B16896.133;42141 B16896.162;46462 B16896.134;42463 B16896.174;43137 B16896.135;46633 B16896.182;46894 B16896.136;42463 B16896.176;46633 B16896.188;43137 B16896.164;46894 B16896.138;47361 B16896.196;47399 B16896.139;47399 B16896.156;47492 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-337361) 33554432, degreeTerms% "14805 1;14811 -1;26343 -1;30048 -1;30084 -1;36306 -1;33475 -1;36332 -1;41370 -1;42539 -1;33594 -1;41287 -1;36460 -1;42580 -1;45189 -1;45840 -1;45899 -1;46709 -1;37356 -1;41338 -1;41656 -1;45869 -1;41935 -1;42641 -1;46421 -1;46754 -1;42144 -1;46461 -1;43134 -1;46890 -1;46627 -1;46946 -1;47396 -1;47493 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14811 B16896.165;26343 B16896.109;30048 B16896.110;30084 B16896.111;36306 B16896.112;33475 B16896.113;36332 B16896.114;41370 B16896.184;42539 B16896.116;33594 B16896.117;41287 B16896.118;36460 B16896.119;42580 B16896.120;45189 B16896.121;45840 B16896.122;45899 B16896.123;46709 B16896.124;37356 B16896.125;41338 B16896.126;41656 B16896.127;45869 B16896.128;41935 B16896.187;42641 B16896.130;46421 B16896.185;46754 B16896.132;42144 B16896.133;46461 B16896.134;43134 B16896.135;46890 B16896.136;46627 B16896.188;46946 B16896.138;47396 B16896.139;47493 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2156895) 67108864, degreeTerms% "14805 1;14810 -1;26373 -1;30048 -1;33494 -1;36306 -1;30128 -1;36332 -1;41391 -1;42539 -1;37371 -1;41287 -1;41936 -1;42580 -1;41709 -1;45840 -1;46430 -1;46709 -1;33660 -1;41338 -1;45239 -1;45869 -1;36507 -1;42641 -1;45936 -1;46754 -1;42216 -1;46461 -1;46623 -1;46890 -1;43183 -1;46946 -1;47426 -1;47493 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14810 B16896.165;26373 B16896.166;30048 B16896.110;33494 B16896.142;36306 B16896.112;30128 B16896.167;36332 B16896.114;41391 B16896.190;42539 B16896.116;37371 B16896.158;41287 B16896.118;41936 B16896.146;42580 B16896.120;41709 B16896.160;45840 B16896.122;46430 B16896.191;46709 B16896.124;33660 B16896.168;41338 B16896.126;45239 B16896.150;45869 B16896.128;36507 B16896.169;42641 B16896.130;45936 B16896.152;46754 B16896.132;42216 B16896.162;46461 B16896.134;46623 B16896.154;46890 B16896.136;43183 B16896.164;46946 B16896.138;47426 B16896.156;47493 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-380211) 33554432, degreeTerms% "14805 1;14809 -1;27067 -1;30084 -1;33494 -1;36306 -1;38916 -1;41370 -1;41391 -1;42539 -1;34051 -1;36460 -1;41936 -1;42580 -1;45412 -1;45899 -1;46430 -1;46709 -1;39217 -1;41656 -1;45239 -1;45869 -1;45419 -1;46421 -1;45936 -1;46754 -1;42460 -1;43134 -1;46623 -1;46890 -1;47359 -1;47396 -1;47426 -1;47493 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14809 B16896.165;27067 B16896.141;30084 B16896.111;33494 B16896.142;36306 B16896.112;38916 B16896.143;41370 B16896.184;41391 B16896.190;42539 B16896.116;34051 B16896.145;36460 B16896.119;41936 B16896.146;42580 B16896.120;45412 B16896.178;45899 B16896.123;46430 B16896.191;46709 B16896.124;39217 B16896.149;41656 B16896.127;45239 B16896.150;45869 B16896.128;45419 B16896.179;46421 B16896.185;45936 B16896.152;46754 B16896.132;42460 B16896.174;43134 B16896.135;46623 B16896.154;46890 B16896.136;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1370703) 67108864, degreeTerms% "14805 1;14808 -1;27071 -1;33475 -1;30128 -1;36332 -1;38916 -1;41370 -1;41391 -1;42539 -1;39215 -1;45189 -1;41709 -1;45840 -1;45412 -1;45899 -1;46430 -1;46709 -1;34058 -1;41935 -1;36507 -1;42641 -1;45419 -1;46421 -1;45936 -1;46754 -1;42492 -1;46627 -1;43183 -1;46946 -1;47359 -1;47396 -1;47426 -1;47493 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14808 B16896.165;27071 B16896.171;33475 B16896.113;30128 B16896.167;36332 B16896.114;38916 B16896.143;41370 B16896.184;41391 B16896.190;42539 B16896.116;39215 B16896.159;45189 B16896.121;41709 B16896.160;45840 B16896.122;45412 B16896.178;45899 B16896.123;46430 B16896.191;46709 B16896.124;34058 B16896.172;41935 B16896.187;36507 B16896.169;42641 B16896.130;45419 B16896.179;46421 B16896.185;45936 B16896.152;46754 B16896.132;42492 B16896.163;46627 B16896.188;43183 B16896.164;46946 B16896.138;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-107607) 16777216, degreeTerms% "14805 1;14807 -1;30528 -1;33594 -1;37371 -1;41287 -1;34051 -1;36460 -1;41936 -1;42580 -1;39215 -1;45189 -1;41709 -1;45840 -1;45412 -1;45899 -1;46430 -1;46709 -1;37613 -1;42144 -1;42216 -1;46461 -1;42460 -1;43134 -1;46623 -1;46890 -1;42492 -1;46627 -1;43183 -1;46946 -1;47359 -1;47396 -1;47426 -1;47493 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14807 B16896.165;30528 B16896.157;33594 B16896.117;37371 B16896.158;41287 B16896.118;34051 B16896.145;36460 B16896.119;41936 B16896.146;42580 B16896.120;39215 B16896.159;45189 B16896.121;41709 B16896.160;45840 B16896.122;45412 B16896.178;45899 B16896.123;46430 B16896.191;46709 B16896.124;37613 B16896.161;42144 B16896.133;42216 B16896.162;46461 B16896.134;42460 B16896.174;43134 B16896.135;46623 B16896.154;46890 B16896.136;42492 B16896.163;46627 B16896.188;43183 B16896.164;46946 B16896.138;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14805 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1060541) 67108864, degreeTerms% "14805 1;14806 -1;30583 -1;37356 -1;33660 -1;41338 -1;39217 -1;41656 -1;45239 -1;45869 -1;34058 -1;41935 -1;36507 -1;42641 -1;45419 -1;46421 -1;45936 -1;46754 -1;37613 -1;42144 -1;42216 -1;46461 -1;42460 -1;43134 -1;46623 -1;46890 -1;42492 -1;46627 -1;43183 -1;46946 -1;47359 -1;47396 -1;47426 -1;47493 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14806 B16896.165;30583 B16896.173;37356 B16896.125;33660 B16896.168;41338 B16896.126;39217 B16896.149;41656 B16896.127;45239 B16896.150;45869 B16896.128;34058 B16896.172;41935 B16896.187;36507 B16896.169;42641 B16896.130;45419 B16896.179;46421 B16896.185;45936 B16896.152;46754 B16896.132;37613 B16896.161;42144 B16896.133;42216 B16896.162;46461 B16896.134;42460 B16896.174;43134 B16896.135;46623 B16896.154;46890 B16896.136;42492 B16896.163;46627 B16896.188;43183 B16896.164;46946 B16896.138;47359 B16896.196;47396 B16896.139;47426 B16896.156;47493 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-341723) 67108864, degreeTerms% "14812 1;14818 -1;26344 -1;30049 -1;30085 -1;36307 -1;33481 -1;36335 -1;41371 -1;42541 -1;33593 -1;41288 -1;36459 -1;42581 -1;45195 -1;45841 -1;45900 -1;46710 -1;37352 -1;41336 -1;41654 -1;45871 -1;41962 -1;42661 -1;46424 -1;46758 -1;42140 -1;46460 -1;43132 -1;46889 -1;46653 -1;46955 -1;47397 -1;47494 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14818 B16896.165;26344 B16896.109;30049 B16896.110;30085 B16896.111;36307 B16896.112;33481 B16896.113;36335 B16896.114;41371 B16896.184;42541 B16896.116;33593 B16896.117;41288 B16896.118;36459 B16896.119;42581 B16896.120;45195 B16896.121;45841 B16896.122;45900 B16896.123;46710 B16896.124;37352 B16896.125;41336 B16896.126;41654 B16896.127;45871 B16896.128;41962 B16896.187;42661 B16896.130;46424 B16896.185;46758 B16896.132;42140 B16896.133;46460 B16896.134;43132 B16896.135;46889 B16896.136;46653 B16896.188;46955 B16896.138;47397 B16896.139;47494 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-630207) 67108864, degreeTerms% "14812 1;14817 -1;26375 -1;30049 -1;33500 -1;36307 -1;30143 -1;36335 -1;41401 -1;42541 -1;37372 -1;41288 -1;41945 -1;42581 -1;41721 -1;45841 -1;46438 -1;46710 -1;33646 -1;41336 -1;45232 -1;45871 -1;36513 -1;42661 -1;45950 -1;46758 -1;42198 -1;46460 -1;46612 -1;46889 -1;43190 -1;46955 -1;47430 -1;47494 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14817 B16896.165;26375 B16896.166;30049 B16896.110;33500 B16896.142;36307 B16896.112;30143 B16896.167;36335 B16896.114;41401 B16896.190;42541 B16896.116;37372 B16896.158;41288 B16896.118;41945 B16896.181;42581 B16896.120;41721 B16896.160;45841 B16896.122;46438 B16896.148;46710 B16896.124;33646 B16896.168;41336 B16896.126;45232 B16896.150;45871 B16896.128;36513 B16896.169;42661 B16896.130;45950 B16896.152;46758 B16896.132;42198 B16896.162;46460 B16896.134;46612 B16896.182;46889 B16896.136;43190 B16896.164;46955 B16896.138;47430 B16896.189;47494 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-213145) 67108864, degreeTerms% "14812 1;14816 -1;27076 -1;30085 -1;33500 -1;36307 -1;38934 -1;41371 -1;41401 -1;42541 -1;34041 -1;36459 -1;41945 -1;42581 -1;45423 -1;45900 -1;46438 -1;46710 -1;39196 -1;41654 -1;45232 -1;45871 -1;45439 -1;46424 -1;45950 -1;46758 -1;42458 -1;43132 -1;46612 -1;46889 -1;47358 -1;47397 -1;47430 -1;47494 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14816 B16896.165;27076 B16896.141;30085 B16896.111;33500 B16896.142;36307 B16896.112;38934 B16896.143;41371 B16896.184;41401 B16896.190;42541 B16896.116;34041 B16896.145;36459 B16896.119;41945 B16896.181;42581 B16896.120;45423 B16896.178;45900 B16896.123;46438 B16896.148;46710 B16896.124;39196 B16896.149;41654 B16896.127;45232 B16896.150;45871 B16896.128;45439 B16896.179;46424 B16896.185;45950 B16896.152;46758 B16896.132;42458 B16896.153;43132 B16896.135;46612 B16896.182;46889 B16896.136;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1062399) 67108864, degreeTerms% "14812 1;14815 -1;27116 -1;33481 -1;30143 -1;36335 -1;38934 -1;41371 -1;41401 -1;42541 -1;39245 -1;45195 -1;41721 -1;45841 -1;45423 -1;45900 -1;46438 -1;46710 -1;34088 -1;41962 -1;36513 -1;42661 -1;45439 -1;46424 -1;45950 -1;46758 -1;42483 -1;46653 -1;43190 -1;46955 -1;47358 -1;47397 -1;47430 -1;47494 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14815 B16896.165;27116 B16896.171;33481 B16896.113;30143 B16896.167;36335 B16896.114;38934 B16896.143;41371 B16896.184;41401 B16896.190;42541 B16896.116;39245 B16896.159;45195 B16896.121;41721 B16896.160;45841 B16896.122;45423 B16896.178;45900 B16896.123;46438 B16896.148;46710 B16896.124;34088 B16896.172;41962 B16896.187;36513 B16896.169;42661 B16896.130;45439 B16896.179;46424 B16896.185;45950 B16896.152;46758 B16896.132;42483 B16896.176;46653 B16896.188;43190 B16896.164;46955 B16896.138;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-12099) 2097152, degreeTerms% "14812 1;14814 -1;30527 -1;33593 -1;37372 -1;41288 -1;34041 -1;36459 -1;41945 -1;42581 -1;39245 -1;45195 -1;41721 -1;45841 -1;45423 -1;45900 -1;46438 -1;46710 -1;37607 -1;42140 -1;42198 -1;46460 -1;42458 -1;43132 -1;46612 -1;46889 -1;42483 -1;46653 -1;43190 -1;46955 -1;47358 -1;47397 -1;47430 -1;47494 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14814 B16896.165;30527 B16896.157;33593 B16896.117;37372 B16896.158;41288 B16896.118;34041 B16896.145;36459 B16896.119;41945 B16896.181;42581 B16896.120;39245 B16896.159;45195 B16896.121;41721 B16896.160;45841 B16896.122;45423 B16896.178;45900 B16896.123;46438 B16896.148;46710 B16896.124;37607 B16896.161;42140 B16896.133;42198 B16896.162;46460 B16896.134;42458 B16896.153;43132 B16896.135;46612 B16896.182;46889 B16896.136;42483 B16896.176;46653 B16896.188;43190 B16896.164;46955 B16896.138;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14812 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (7365) 4194304, degreeTerms% "14812 1;14813 -1;30548 -1;37352 -1;33646 -1;41336 -1;39196 -1;41654 -1;45232 -1;45871 -1;34088 -1;41962 -1;36513 -1;42661 -1;45439 -1;46424 -1;45950 -1;46758 -1;37607 -1;42140 -1;42198 -1;46460 -1;42458 -1;43132 -1;46612 -1;46889 -1;42483 -1;46653 -1;43190 -1;46955 -1;47358 -1;47397 -1;47430 -1;47494 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14813 B16896.165;30548 B16896.173;37352 B16896.125;33646 B16896.168;41336 B16896.126;39196 B16896.149;41654 B16896.127;45232 B16896.150;45871 B16896.128;34088 B16896.172;41962 B16896.187;36513 B16896.169;42661 B16896.130;45439 B16896.179;46424 B16896.185;45950 B16896.152;46758 B16896.132;37607 B16896.161;42140 B16896.133;42198 B16896.162;46460 B16896.134;42458 B16896.153;43132 B16896.135;46612 B16896.182;46889 B16896.136;42483 B16896.176;46653 B16896.188;43190 B16896.164;46955 B16896.138;47358 B16896.196;47397 B16896.139;47430 B16896.189;47494 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1134023) 67108864, degreeTerms% "14819 1;14825 -1;26345 -1;30050 -1;30089 -1;36308 -1;33476 -1;36333 -1;41372 -1;42543 -1;33590 -1;41285 -1;36462 -1;42586 -1;45188 -1;45842 -1;45903 -1;46713 -1;37357 -1;41339 -1;41661 -1;45870 -1;41943 -1;42647 -1;46423 -1;46755 -1;42138 -1;46458 -1;43136 -1;46892 -1;46619 -1;46941 -1;47400 -1;47495 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14825 B16896.165;26345 B16896.109;30050 B16896.110;30089 B16896.111;36308 B16896.112;33476 B16896.113;36333 B16896.114;41372 B16896.184;42543 B16896.116;33590 B16896.117;41285 B16896.118;36462 B16896.119;42586 B16896.120;45188 B16896.121;45842 B16896.122;45903 B16896.123;46713 B16896.124;37357 B16896.125;41339 B16896.126;41661 B16896.127;45870 B16896.128;41943 B16896.187;42647 B16896.130;46423 B16896.185;46755 B16896.132;42138 B16896.133;46458 B16896.134;43136 B16896.135;46892 B16896.136;46619 B16896.188;46941 B16896.138;47400 B16896.139;47495 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2083809) 67108864, degreeTerms% "14819 1;14824 -1;26374 -1;30050 -1;33514 -1;36308 -1;30133 -1;36333 -1;41397 -1;42543 -1;37367 -1;41285 -1;41967 -1;42586 -1;41696 -1;45842 -1;46440 -1;46713 -1;33658 -1;41339 -1;45260 -1;45870 -1;36501 -1;42647 -1;45942 -1;46755 -1;42209 -1;46458 -1;46632 -1;46892 -1;43171 -1;46941 -1;47429 -1;47495 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14824 B16896.165;26374 B16896.166;30050 B16896.110;33514 B16896.142;36308 B16896.112;30133 B16896.167;36333 B16896.114;41397 B16896.190;42543 B16896.116;37367 B16896.158;41285 B16896.118;41967 B16896.181;42586 B16896.120;41696 B16896.160;45842 B16896.122;46440 B16896.148;46713 B16896.124;33658 B16896.168;41339 B16896.126;45260 B16896.150;45870 B16896.128;36501 B16896.169;42647 B16896.130;45942 B16896.152;46755 B16896.132;42209 B16896.162;46458 B16896.134;46632 B16896.182;46892 B16896.136;43171 B16896.164;46941 B16896.138;47429 B16896.156;47495 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1471313) 67108864, degreeTerms% "14819 1;14823 -1;27102 -1;30089 -1;33514 -1;36308 -1;38937 -1;41372 -1;41397 -1;42543 -1;34070 -1;36462 -1;41967 -1;42586 -1;45432 -1;45903 -1;46440 -1;46713 -1;39256 -1;41661 -1;45260 -1;45870 -1;45430 -1;46423 -1;45942 -1;46755 -1;42456 -1;43136 -1;46632 -1;46892 -1;47355 -1;47400 -1;47429 -1;47495 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14823 B16896.165;27102 B16896.141;30089 B16896.111;33514 B16896.142;36308 B16896.112;38937 B16896.170;41372 B16896.184;41397 B16896.190;42543 B16896.116;34070 B16896.145;36462 B16896.119;41967 B16896.181;42586 B16896.120;45432 B16896.178;45903 B16896.123;46440 B16896.148;46713 B16896.124;39256 B16896.149;41661 B16896.127;45260 B16896.150;45870 B16896.128;45430 B16896.179;46423 B16896.185;45942 B16896.152;46755 B16896.132;42456 B16896.174;43136 B16896.135;46632 B16896.182;46892 B16896.136;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-42587) 1048576, degreeTerms% "14819 1;14822 -1;27080 -1;33476 -1;30133 -1;36333 -1;38937 -1;41372 -1;41397 -1;42543 -1;39194 -1;45188 -1;41696 -1;45842 -1;45432 -1;45903 -1;46440 -1;46713 -1;34048 -1;41943 -1;36501 -1;42647 -1;45430 -1;46423 -1;45942 -1;46755 -1;42465 -1;46619 -1;43171 -1;46941 -1;47355 -1;47400 -1;47429 -1;47495 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14822 B16896.165;27080 B16896.171;33476 B16896.113;30133 B16896.167;36333 B16896.114;38937 B16896.170;41372 B16896.184;41397 B16896.190;42543 B16896.116;39194 B16896.159;45188 B16896.121;41696 B16896.160;45842 B16896.122;45432 B16896.178;45903 B16896.123;46440 B16896.148;46713 B16896.124;34048 B16896.172;41943 B16896.187;36501 B16896.169;42647 B16896.130;45430 B16896.179;46423 B16896.185;45942 B16896.152;46755 B16896.132;42465 B16896.163;46619 B16896.188;43171 B16896.164;46941 B16896.138;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-241275) 16777216, degreeTerms% "14819 1;14821 -1;30521 -1;33590 -1;37367 -1;41285 -1;34070 -1;36462 -1;41967 -1;42586 -1;39194 -1;45188 -1;41696 -1;45842 -1;45432 -1;45903 -1;46440 -1;46713 -1;37604 -1;42138 -1;42209 -1;46458 -1;42456 -1;43136 -1;46632 -1;46892 -1;42465 -1;46619 -1;43171 -1;46941 -1;47355 -1;47400 -1;47429 -1;47495 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14821 B16896.165;30521 B16896.157;33590 B16896.117;37367 B16896.158;41285 B16896.118;34070 B16896.145;36462 B16896.119;41967 B16896.181;42586 B16896.120;39194 B16896.159;45188 B16896.121;41696 B16896.160;45842 B16896.122;45432 B16896.178;45903 B16896.123;46440 B16896.148;46713 B16896.124;37604 B16896.161;42138 B16896.133;42209 B16896.162;46458 B16896.134;42456 B16896.174;43136 B16896.135;46632 B16896.182;46892 B16896.136;42465 B16896.163;46619 B16896.188;43171 B16896.164;46941 B16896.138;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14819 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2513019) 67108864, degreeTerms% "14819 1;14820 -1;30581 -1;37357 -1;33658 -1;41339 -1;39256 -1;41661 -1;45260 -1;45870 -1;34048 -1;41943 -1;36501 -1;42647 -1;45430 -1;46423 -1;45942 -1;46755 -1;37604 -1;42138 -1;42209 -1;46458 -1;42456 -1;43136 -1;46632 -1;46892 -1;42465 -1;46619 -1;43171 -1;46941 -1;47355 -1;47400 -1;47429 -1;47495 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14820 B16896.165;30581 B16896.173;37357 B16896.125;33658 B16896.168;41339 B16896.126;39256 B16896.149;41661 B16896.127;45260 B16896.150;45870 B16896.128;34048 B16896.172;41943 B16896.187;36501 B16896.169;42647 B16896.130;45430 B16896.179;46423 B16896.185;45942 B16896.152;46755 B16896.132;37604 B16896.161;42138 B16896.133;42209 B16896.162;46458 B16896.134;42456 B16896.174;43136 B16896.135;46632 B16896.182;46892 B16896.136;42465 B16896.163;46619 B16896.188;43171 B16896.164;46941 B16896.138;47355 B16896.197;47400 B16896.139;47429 B16896.156;47495 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-734617) 67108864, degreeTerms% "14826 1;14832 -1;26346 -1;30051 -1;30100 -1;36309 -1;33463 -1;36325 -1;41374 -1;42544 -1;33607 -1;41300 -1;36473 -1;42610 -1;45207 -1;45845 -1;45917 -1;46714 -1;37316 -1;41319 -1;41637 -1;45860 -1;41950 -1;42650 -1;46408 -1;46744 -1;42145 -1;46472 -1;43138 -1;46909 -1;46635 -1;46947 -1;47411 -1;47496 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14832 B16896.165;26346 B16896.109;30051 B16896.110;30100 B16896.111;36309 B16896.112;33463 B16896.113;36325 B16896.114;41374 B16896.184;42544 B16896.116;33607 B16896.117;41300 B16896.118;36473 B16896.119;42610 B16896.120;45207 B16896.121;45845 B16896.122;45917 B16896.123;46714 B16896.124;37316 B16896.125;41319 B16896.126;41637 B16896.127;45860 B16896.128;41950 B16896.187;42650 B16896.130;46408 B16896.185;46744 B16896.132;42145 B16896.133;46472 B16896.134;43138 B16896.135;46909 B16896.136;46635 B16896.188;46947 B16896.138;47411 B16896.139;47496 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-76593) 8388608, degreeTerms% "14826 1;14831 -1;26367 -1;30051 -1;33515 -1;36309 -1;30139 -1;36325 -1;41398 -1;42544 -1;37388 -1;41300 -1;41973 -1;42610 -1;41725 -1;45845 -1;46442 -1;46714 -1;33634 -1;41319 -1;45247 -1;45860 -1;36508 -1;42650 -1;45945 -1;46744 -1;42187 -1;46472 -1;46644 -1;46909 -1;43184 -1;46947 -1;47423 -1;47496 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14831 B16896.165;26367 B16896.166;30051 B16896.110;33515 B16896.142;36309 B16896.112;30139 B16896.167;36325 B16896.114;41398 B16896.144;42544 B16896.116;37388 B16896.158;41300 B16896.118;41973 B16896.146;42610 B16896.120;41725 B16896.160;45845 B16896.122;46442 B16896.148;46714 B16896.124;33634 B16896.168;41319 B16896.126;45247 B16896.150;45860 B16896.128;36508 B16896.169;42650 B16896.130;45945 B16896.152;46744 B16896.132;42187 B16896.162;46472 B16896.134;46644 B16896.154;46909 B16896.136;43184 B16896.164;46947 B16896.138;47423 B16896.189;47496 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-282839) 33554432, degreeTerms% "14826 1;14830 -1;27108 -1;30100 -1;33515 -1;36309 -1;38952 -1;41374 -1;41398 -1;42544 -1;34098 -1;36473 -1;41973 -1;42610 -1;45450 -1;45917 -1;46442 -1;46714 -1;39231 -1;41637 -1;45247 -1;45860 -1;45444 -1;46408 -1;45945 -1;46744 -1;42494 -1;43138 -1;46644 -1;46909 -1;47362 -1;47411 -1;47423 -1;47496 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14830 B16896.165;27108 B16896.141;30100 B16896.111;33515 B16896.142;36309 B16896.112;38952 B16896.143;41374 B16896.184;41398 B16896.144;42544 B16896.116;34098 B16896.145;36473 B16896.119;41973 B16896.146;42610 B16896.120;45450 B16896.147;45917 B16896.123;46442 B16896.148;46714 B16896.124;39231 B16896.149;41637 B16896.127;45247 B16896.150;45860 B16896.128;45444 B16896.179;46408 B16896.185;45945 B16896.152;46744 B16896.132;42494 B16896.153;43138 B16896.135;46644 B16896.154;46909 B16896.136;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-534785) 67108864, degreeTerms% "14826 1;14829 -1;27112 -1;33463 -1;30139 -1;36325 -1;38952 -1;41374 -1;41398 -1;42544 -1;39264 -1;45207 -1;41725 -1;45845 -1;45450 -1;45917 -1;46442 -1;46714 -1;34076 -1;41950 -1;36508 -1;42650 -1;45444 -1;46408 -1;45945 -1;46744 -1;42467 -1;46635 -1;43184 -1;46947 -1;47362 -1;47411 -1;47423 -1;47496 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14829 B16896.165;27112 B16896.171;33463 B16896.113;30139 B16896.167;36325 B16896.114;38952 B16896.143;41374 B16896.184;41398 B16896.144;42544 B16896.116;39264 B16896.159;45207 B16896.121;41725 B16896.160;45845 B16896.122;45450 B16896.147;45917 B16896.123;46442 B16896.148;46714 B16896.124;34076 B16896.172;41950 B16896.187;36508 B16896.169;42650 B16896.130;45444 B16896.179;46408 B16896.185;45945 B16896.152;46744 B16896.132;42467 B16896.176;46635 B16896.188;43184 B16896.164;46947 B16896.138;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-206345) 33554432, degreeTerms% "14826 1;14828 -1;30564 -1;33607 -1;37388 -1;41300 -1;34098 -1;36473 -1;41973 -1;42610 -1;39264 -1;45207 -1;41725 -1;45845 -1;45450 -1;45917 -1;46442 -1;46714 -1;37614 -1;42145 -1;42187 -1;46472 -1;42494 -1;43138 -1;46644 -1;46909 -1;42467 -1;46635 -1;43184 -1;46947 -1;47362 -1;47411 -1;47423 -1;47496 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14828 B16896.165;30564 B16896.157;33607 B16896.117;37388 B16896.158;41300 B16896.118;34098 B16896.145;36473 B16896.119;41973 B16896.146;42610 B16896.120;39264 B16896.159;45207 B16896.121;41725 B16896.160;45845 B16896.122;45450 B16896.147;45917 B16896.123;46442 B16896.148;46714 B16896.124;37614 B16896.177;42145 B16896.133;42187 B16896.162;46472 B16896.134;42494 B16896.153;43138 B16896.135;46644 B16896.154;46909 B16896.136;42467 B16896.176;46635 B16896.188;43184 B16896.164;46947 B16896.138;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14826 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-105905) 33554432, degreeTerms% "14826 1;14827 -1;30530 -1;37316 -1;33634 -1;41319 -1;39231 -1;41637 -1;45247 -1;45860 -1;34076 -1;41950 -1;36508 -1;42650 -1;45444 -1;46408 -1;45945 -1;46744 -1;37614 -1;42145 -1;42187 -1;46472 -1;42494 -1;43138 -1;46644 -1;46909 -1;42467 -1;46635 -1;43184 -1;46947 -1;47362 -1;47411 -1;47423 -1;47496 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14827 B16896.165;30530 B16896.173;37316 B16896.125;33634 B16896.168;41319 B16896.126;39231 B16896.149;41637 B16896.127;45247 B16896.150;45860 B16896.128;34076 B16896.172;41950 B16896.187;36508 B16896.169;42650 B16896.130;45444 B16896.179;46408 B16896.185;45945 B16896.152;46744 B16896.132;37614 B16896.177;42145 B16896.133;42187 B16896.162;46472 B16896.134;42494 B16896.153;43138 B16896.135;46644 B16896.154;46909 B16896.136;42467 B16896.176;46635 B16896.188;43184 B16896.164;46947 B16896.138;47362 B16896.195;47411 B16896.139;47423 B16896.189;47496 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (706155) 67108864, degreeTerms% "14833 1;14836 -1;26349 -1;30053 -1;30106 -1;36312 -2;33471 -1;41382 -1;42545 -1;33610 -1;41302 -2;36478 -1;42615 -2;45212 -1;45847 -2;45921 -1;46717 -2;37325 -1;41648 -1;41958 -1;46416 -1;42149 -1;46475 -1;43144 -1;46914 -2;46639 -1;47416 -1;47497 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14836 B16896.108;26349 B16896.109;30053 B16896.110;30106 B16896.111;36312 B16896.112;33471 B16896.113;36312 B16896.114;41382 B16896.184;42545 B16896.116;33610 B16896.117;41302 B16896.118;36478 B16896.119;42615 B16896.120;45212 B16896.121;45847 B16896.122;45921 B16896.123;46717 B16896.124;37325 B16896.125;41302 B16896.126;41648 B16896.127;45847 B16896.128;41958 B16896.187;42615 B16896.130;46416 B16896.185;46717 B16896.132;42149 B16896.133;46475 B16896.134;43144 B16896.135;46914 B16896.136;46639 B16896.188;46914 B16896.138;47416 B16896.139;47497 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (706155) 67108864, degreeTerms% "14833 1;14836 -1;26349 -1;30053 -1;33471 -1;36312 -2;30106 -1;41382 -1;42545 -1;37325 -1;41302 -2;41958 -1;42615 -2;41648 -1;45847 -2;46416 -1;46717 -2;33610 -1;45212 -1;36478 -1;45921 -1;42149 -1;46475 -1;46639 -1;46914 -2;43144 -1;47416 -1;47497 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14836 B16896.108;26349 B16896.109;30053 B16896.110;30106 B16896.111;36312 B16896.112;33471 B16896.113;36312 B16896.114;41382 B16896.184;42545 B16896.116;33610 B16896.117;41302 B16896.118;36478 B16896.119;42615 B16896.120;45212 B16896.121;45847 B16896.122;45921 B16896.123;46717 B16896.124;37325 B16896.125;41302 B16896.126;41648 B16896.127;45847 B16896.128;41958 B16896.187;42615 B16896.130;46416 B16896.185;46717 B16896.132;42149 B16896.133;46475 B16896.134;43144 B16896.135;46914 B16896.136;46639 B16896.188;46914 B16896.138;47416 B16896.139;47497 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4385725) 33554432, degreeTerms% "14833 1;14835 -1;27109 -1;30106 -1;33471 -1;36312 -1;38953 -1;41382 -2;42545 -1;34080 -1;36478 -1;41958 -1;42615 -1;45448 -2;45921 -2;46416 -2;46717 -2;39237 -1;41648 -1;45212 -1;45847 -1;42473 -1;43144 -1;46639 -1;46914 -1;47364 -1;47416 -2;47497 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14835 B16896.108;27109 B16896.141;30106 B16896.111;33471 B16896.142;36312 B16896.112;38953 B16896.143;41382 B16896.184;41382 B16896.190;42545 B16896.116;34080 B16896.145;36478 B16896.119;41958 B16896.181;42615 B16896.120;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B16896.124;39237 B16896.149;41648 B16896.127;45212 B16896.150;45847 B16896.128;45448 B16896.179;46416 B16896.185;45921 B16896.152;46717 B16896.132;42473 B16896.174;43144 B16896.135;46639 B16896.182;46914 B16896.136;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4385725) 33554432, degreeTerms% "14833 1;14835 -1;27109 -1;33471 -1;30106 -1;36312 -1;38953 -1;41382 -2;42545 -1;39237 -1;45212 -1;41648 -1;45847 -1;45448 -2;45921 -2;46416 -2;46717 -2;34080 -1;41958 -1;36478 -1;42615 -1;42473 -1;46639 -1;43144 -1;46914 -1;47364 -1;47416 -2;47497 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14835 B16896.108;27109 B16896.141;30106 B16896.111;33471 B16896.142;36312 B16896.112;38953 B16896.143;41382 B16896.184;41382 B16896.190;42545 B16896.116;34080 B16896.145;36478 B16896.119;41958 B16896.181;42615 B16896.120;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B16896.124;39237 B16896.149;41648 B16896.127;45212 B16896.150;45847 B16896.128;45448 B16896.179;46416 B16896.185;45921 B16896.152;46717 B16896.132;42473 B16896.174;43144 B16896.135;46639 B16896.182;46914 B16896.136;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (480085) 67108864, degreeTerms% "14833 1;14834 -1;30534 -1;33610 -1;37325 -1;41302 -1;34080 -1;36478 -1;41958 -1;42615 -1;39237 -1;45212 -1;41648 -1;45847 -1;45448 -1;45921 -1;46416 -1;46717 -1;37617 -1;42149 -2;46475 -1;42473 -2;43144 -2;46639 -2;46914 -2;47364 -1;47416 -2;47497 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14834 B16896.108;30534 B16896.157;33610 B16896.117;37325 B16896.158;41302 B16896.118;34080 B16896.145;36478 B16896.119;41958 B16896.181;42615 B16896.120;39237 B16896.159;45212 B16896.121;41648 B16896.160;45847 B16896.122;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B16896.124;37617 B16896.161;42149 B16896.133;42149 B16896.162;46475 B16896.134;42473 B16896.174;43144 B16896.135;46639 B16896.182;46914 B16896.136;42473 B16896.176;46639 B16896.188;43144 B16896.164;46914 B16896.138;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14833 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (480085) 67108864, degreeTerms% "14833 1;14834 -1;30534 -1;37325 -1;33610 -1;41302 -1;39237 -1;41648 -1;45212 -1;45847 -1;34080 -1;41958 -1;36478 -1;42615 -1;45448 -1;46416 -1;45921 -1;46717 -1;37617 -1;42149 -2;46475 -1;42473 -2;43144 -2;46639 -2;46914 -2;47364 -1;47416 -2;47497 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14834 B16896.108;30534 B16896.157;33610 B16896.117;37325 B16896.158;41302 B16896.118;34080 B16896.145;36478 B16896.119;41958 B16896.181;42615 B16896.120;39237 B16896.159;45212 B16896.121;41648 B16896.160;45847 B16896.122;45448 B16896.178;45921 B16896.123;46416 B16896.191;46717 B16896.124;37617 B16896.161;42149 B16896.133;42149 B16896.162;46475 B16896.134;42473 B16896.174;43144 B16896.135;46639 B16896.182;46914 B16896.136;42473 B16896.176;46639 B16896.188;43144 B16896.164;46914 B16896.138;47364 B16896.197;47416 B16896.139;47416 B16896.156;47497 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-553073) 16777216, degreeTerms% "14837 1;14843 -1;26351 -1;30055 -1;30103 -1;36315 -1;33466 -1;36327 -1;41376 -1;42546 -1;33615 -1;41308 -1;36477 -1;42613 -1;45210 -1;45849 -1;45919 -1;46720 -1;37326 -1;41325 -1;41644 -1;45863 -1;41934 -1;42639 -1;46411 -1;46747 -1;42156 -1;46480 -1;43143 -1;46913 -1;46624 -1;46943 -1;47414 -1;47498 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14843 B16896.165;26351 B16896.109;30055 B16896.110;30103 B16896.111;36315 B16896.112;33466 B16896.113;36327 B16896.114;41376 B16896.184;42546 B16896.116;33615 B16896.117;41308 B16896.118;36477 B16896.119;42613 B16896.120;45210 B16896.121;45849 B16896.122;45919 B16896.123;46720 B16896.124;37326 B16896.125;41325 B16896.126;41644 B16896.127;45863 B16896.128;41934 B16896.187;42639 B16896.130;46411 B16896.185;46747 B16896.132;42156 B16896.133;46480 B16896.134;43143 B16896.135;46913 B16896.136;46624 B16896.188;46943 B16896.138;47414 B16896.139;47498 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14837 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1656131) 33554432, degreeTerms% "14837 1;14842 -1;26369 -1;30055 -1;33495 -1;36315 -1;30127 -1;36327 -1;41390 -1;42546 -1;37389 -1;41308 -1;41938 -1;42613 -1;41711 -1;45849 -1;46431 -1;46720 -1;33639 -1;41325 -1;45236 -1;45863 -1;36504 -1;42639 -1;45935 -1;46747 -1;42194 -1;46480 -1;46625 -1;46913 -1;43181 -1;46943 -1;47425 -1;47498 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14842 B16896.165;26369 B16896.166;30055 B16896.110;33495 B16896.142;36315 B16896.112;30127 B16896.167;36327 B16896.114;41390 B16896.190;42546 B16896.116;37389 B16896.158;41308 B16896.118;41938 B16896.146;42613 B16896.120;41711 B16896.160;45849 B16896.122;46431 B16896.191;46720 B16896.124;33639 B16896.168;41325 B16896.126;45236 B16896.150;45863 B16896.128;36504 B16896.169;42639 B16896.130;45935 B16896.152;46747 B16896.132;42194 B16896.162;46480 B16896.134;46625 B16896.154;46913 B16896.136;43181 B16896.164;46943 B16896.138;47425 B16896.156;47498 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17072
end
