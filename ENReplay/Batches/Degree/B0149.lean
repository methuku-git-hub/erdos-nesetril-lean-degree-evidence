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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09408
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022
public import ENReplay.Keys.P015
public import ENReplay.Keys.P031
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P050
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023
public import ENReplay.Keys.P016

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08090 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-923179) 33554432, degreeTerms% "08090 1;08091 -1;25322 -1;25495 -2;25592 -1;29910 -2;30074 -2;30102 -2;30244 -2;34396 -1;34475 -2;34609 -1;35459 -1;35509 -2;35592 -1;36389 -2;36468 -2;36475 -2;36602 -2;36683 -1;36705 -2;36750 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08091 B09408.141;25322 B09408.142;25495 B09408.89;25495 B09408.159;25592 B09408.90;29910 B09408.131;30074 B09408.91;30102 B09408.118;30244 B09408.92;29910 B09408.160;30102 B09408.93;30074 B09408.119;30244 B09408.152;34396 B09408.132;34475 B09408.95;34475 B09408.156;34609 B09408.96;35459 B09408.143;35509 B09408.105;35509 B09408.161;35592 B09408.106;36389 B09408.135;36468 B09408.107;36475 B09408.126;36602 B09408.108;36389 B09408.162;36475 B09408.109;36468 B09408.127;36602 B09408.154;36683 B09408.136;36705 B09408.111;36705 B09408.158;36750 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1092847) 67108864, degreeTerms% "08094 1;08100 -1;17397 -1;17628 -1;20556 -1;20762 -1;20564 -1;20769 -1;24022 -1;24103 -1;25493 -1;25591 -1;30073 -1;30243 -1;30103 -1;30253 -1;34476 -1;34610 -1;25496 -1;25593 -1;30075 -1;30245 -1;30105 -1;30254 -1;34477 -1;34611 -1;35510 -1;35593 -1;36469 -1;36603 -1;36477 -1;36610 -1;36706 -1;36751 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08100 B09408.80;17397 B09408.81;17628 B09408.82;20556 B09408.83;20762 B09408.84;20564 B09408.85;20769 B09408.86;24022 B09408.87;24103 B09408.88;25493 B09408.89;25591 B09408.90;30073 B09408.91;30243 B09408.92;30103 B09408.93;30253 B09408.94;34476 B09408.95;34610 B09408.96;25496 B09408.97;25593 B09408.98;30075 B09408.99;30245 B09408.100;30105 B09408.101;30254 B09408.102;34477 B09408.103;34611 B09408.104;35510 B09408.105;35593 B09408.106;36469 B09408.107;36603 B09408.108;36477 B09408.109;36610 B09408.110;36706 B09408.111;36751 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1843497) 67108864, degreeTerms% "08094 1;08099 -1;17402 -1;17628 -1;20576 -1;20762 -1;20577 -1;20769 -1;24034 -1;24103 -1;25485 -1;25591 -1;30093 -1;30243 -1;30095 -1;30253 -1;34484 -1;34610 -1;25508 -1;25593 -1;30110 -1;30245 -1;30112 -1;30254 -1;34491 -1;34611 -1;35515 -1;35593 -1;36483 -1;36603 -1;36484 -1;36610 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08099 B09408.80;17402 B09408.113;17628 B09408.82;20576 B09408.114;20762 B09408.84;20577 B09408.115;20769 B09408.86;24034 B09408.116;24103 B09408.88;25485 B09408.117;25591 B09408.90;30093 B09408.118;30243 B09408.92;30095 B09408.119;30253 B09408.94;34484 B09408.120;34610 B09408.96;25508 B09408.121;25593 B09408.98;30110 B09408.122;30245 B09408.100;30112 B09408.123;30254 B09408.102;34491 B09408.124;34611 B09408.104;35515 B09408.125;35593 B09408.106;36483 B09408.126;36603 B09408.108;36484 B09408.127;36610 B09408.110;36712 B09408.128;36751 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (228039) 16777216, degreeTerms% "08094 1;08098 -1;20367 -1;20556 -1;20576 -1;20762 -1;23918 -1;24022 -1;24034 -1;24103 -1;29909 -1;30073 -1;30093 -1;30243 -1;34397 -1;34476 -1;34484 -1;34610 -1;29911 -1;30075 -1;30110 -1;30245 -1;34398 -1;34477 -1;34491 -1;34611 -1;36390 -1;36469 -1;36483 -1;36603 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08098 B09408.80;20367 B09408.129;20556 B09408.83;20576 B09408.114;20762 B09408.84;23918 B09408.130;24022 B09408.87;24034 B09408.116;24103 B09408.88;29909 B09408.131;30073 B09408.91;30093 B09408.118;30243 B09408.92;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;29911 B09408.133;30075 B09408.99;30110 B09408.122;30245 B09408.100;34398 B09408.134;34477 B09408.103;34491 B09408.124;34611 B09408.104;36390 B09408.135;36469 B09408.107;36483 B09408.126;36603 B09408.108;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1670205) 33554432, degreeTerms% "08094 1;08097 -1;20373 -1;20564 -1;20577 -1;20769 -1;23918 -1;24022 -1;24034 -1;24103 -1;29919 -1;30103 -1;30095 -1;30253 -1;34397 -1;34476 -1;34484 -1;34610 -1;29927 -1;30105 -1;30112 -1;30254 -1;34398 -1;34477 -1;34491 -1;34611 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08097 B09408.80;20373 B09408.137;20564 B09408.85;20577 B09408.115;20769 B09408.86;23918 B09408.130;24022 B09408.87;24034 B09408.116;24103 B09408.88;29919 B09408.160;30103 B09408.93;30095 B09408.119;30253 B09408.94;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;29927 B09408.139;30105 B09408.101;30112 B09408.123;30254 B09408.102;34398 B09408.134;34477 B09408.103;34491 B09408.124;34611 B09408.104;36397 B09408.140;36477 B09408.109;36484 B09408.127;36610 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2255297) 67108864, degreeTerms% "08094 1;08096 -1;25314 -1;25493 -1;25485 -1;25591 -1;29909 -1;30073 -1;30093 -1;30243 -1;29919 -1;30103 -1;30095 -1;30253 -1;34397 -1;34476 -1;34484 -1;34610 -1;35460 -1;35510 -1;35515 -1;35593 -1;36390 -1;36469 -1;36483 -1;36603 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08096 B09408.80;25314 B09408.163;25493 B09408.89;25485 B09408.117;25591 B09408.90;29909 B09408.131;30073 B09408.91;30093 B09408.118;30243 B09408.92;29919 B09408.160;30103 B09408.93;30095 B09408.119;30253 B09408.94;34397 B09408.132;34476 B09408.95;34484 B09408.120;34610 B09408.96;35460 B09408.143;35510 B09408.105;35515 B09408.125;35593 B09408.106;36390 B09408.135;36469 B09408.107;36483 B09408.126;36603 B09408.108;36397 B09408.140;36477 B09408.109;36484 B09408.127;36610 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08094 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5465017) 67108864, degreeTerms% "08094 1;08095 -1;25323 -1;25496 -1;25508 -1;25593 -1;29911 -1;30075 -1;30110 -1;30245 -1;29927 -1;30105 -1;30112 -1;30254 -1;34398 -1;34477 -1;34491 -1;34611 -1;35460 -1;35510 -1;35515 -1;35593 -1;36390 -1;36469 -1;36483 -1;36603 -1;36397 -1;36477 -1;36484 -1;36610 -1;36684 -1;36706 -1;36712 -1;36751 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08095 B09408.80;25323 B09408.148;25496 B09408.97;25508 B09408.121;25593 B09408.98;29911 B09408.133;30075 B09408.99;30110 B09408.122;30245 B09408.100;29927 B09408.139;30105 B09408.101;30112 B09408.123;30254 B09408.102;34398 B09408.134;34477 B09408.103;34491 B09408.124;34611 B09408.104;35460 B09408.143;35510 B09408.105;35515 B09408.125;35593 B09408.106;36390 B09408.135;36469 B09408.107;36483 B09408.126;36603 B09408.108;36397 B09408.140;36477 B09408.109;36484 B09408.127;36610 B09408.110;36684 B09408.136;36706 B09408.111;36712 B09408.128;36751 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (141973) 16777216, degreeTerms% "08101 1;08106 -1;17398 -1;17629 -1;20557 -1;20763 -1;20565 -1;20770 -1;24023 -1;24104 -1;25498 -2;25594 -2;30077 -2;30247 -2;30107 -2;30257 -2;34481 -2;34615 -2;35512 -1;35595 -1;36472 -1;36606 -1;36480 -1;36613 -1;36707 -1;36752 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08106 B09408.80;17398 B09408.81;17629 B09408.82;20557 B09408.83;20763 B09408.84;20565 B09408.85;20770 B09408.86;24023 B09408.87;24104 B09408.88;25498 B09408.89;25594 B09408.90;30077 B09408.91;30247 B09408.92;30107 B09408.93;30257 B09408.94;34481 B09408.95;34615 B09408.96;25498 B09408.97;25594 B09408.98;30077 B09408.99;30247 B09408.100;30107 B09408.101;30257 B09408.102;34481 B09408.103;34615 B09408.104;35512 B09408.105;35595 B09408.106;36472 B09408.107;36606 B09408.108;36480 B09408.109;36613 B09408.110;36707 B09408.111;36752 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-714539) 67108864, degreeTerms% "08101 1;08105 -1;17413 -1;17629 -1;20585 -1;20763 -1;20589 -1;20770 -1;24042 -1;24104 -1;25521 -2;25594 -2;30122 -2;30247 -2;30133 -2;30257 -2;34504 -2;34615 -2;35525 -1;35595 -1;36496 -1;36606 -1;36501 -1;36613 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08105 B09408.80;17413 B09408.113;17629 B09408.82;20585 B09408.114;20763 B09408.84;20589 B09408.115;20770 B09408.86;24042 B09408.116;24104 B09408.88;25521 B09408.117;25594 B09408.90;30122 B09408.118;30247 B09408.92;30133 B09408.119;30257 B09408.94;34504 B09408.120;34615 B09408.96;25521 B09408.121;25594 B09408.98;30122 B09408.122;30247 B09408.100;30133 B09408.123;30257 B09408.102;34504 B09408.124;34615 B09408.104;35525 B09408.125;35595 B09408.106;36496 B09408.126;36606 B09408.108;36501 B09408.127;36613 B09408.110;36719 B09408.128;36752 B09408.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (148229) 16777216, degreeTerms% "08101 1;08104 -1;20368 -1;20557 -1;20585 -1;20763 -1;23919 -1;24023 -1;24042 -1;24104 -1;29913 -2;30077 -2;30122 -2;30247 -2;34402 -2;34481 -2;34504 -2;34615 -2;36393 -1;36472 -1;36496 -1;36606 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08104 B09408.80;20368 B09408.129;20557 B09408.83;20585 B09408.114;20763 B09408.84;23919 B09408.130;24023 B09408.87;24042 B09408.116;24104 B09408.88;29913 B09408.131;30077 B09408.91;30122 B09408.118;30247 B09408.92;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;29913 B09408.133;30077 B09408.99;30122 B09408.122;30247 B09408.100;34402 B09408.134;34481 B09408.103;34504 B09408.124;34615 B09408.104;36393 B09408.135;36472 B09408.107;36496 B09408.126;36606 B09408.108;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-820725) 67108864, degreeTerms% "08101 1;08103 -1;20374 -1;20565 -1;20589 -1;20770 -1;23919 -1;24023 -1;24042 -1;24104 -1;29929 -2;30107 -2;30133 -2;30257 -2;34402 -2;34481 -2;34504 -2;34615 -2;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08103 B09408.80;20374 B09408.137;20565 B09408.85;20589 B09408.115;20770 B09408.86;23919 B09408.130;24023 B09408.87;24042 B09408.116;24104 B09408.88;29929 B09408.138;30107 B09408.93;30133 B09408.119;30257 B09408.94;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;29929 B09408.139;30107 B09408.101;30133 B09408.123;30257 B09408.102;34402 B09408.134;34481 B09408.103;34504 B09408.124;34615 B09408.104;36400 B09408.140;36480 B09408.109;36501 B09408.127;36613 B09408.110;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08101 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-259959) 33554432, degreeTerms% "08101 1;08102 -1;25325 -1;25498 -1;25521 -1;25594 -1;29913 -1;30077 -1;30122 -1;30247 -1;29929 -1;30107 -1;30133 -1;30257 -1;34402 -1;34481 -1;34504 -1;34615 -1;35462 -1;35512 -1;35525 -1;35595 -1;36393 -1;36472 -1;36496 -1;36606 -1;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08102 B09408.141;25325 B09408.142;25498 B09408.89;25521 B09408.117;25594 B09408.90;29913 B09408.131;30077 B09408.91;30122 B09408.118;30247 B09408.92;29929 B09408.138;30107 B09408.93;30133 B09408.119;30257 B09408.94;34402 B09408.132;34481 B09408.95;34504 B09408.120;34615 B09408.96;35462 B09408.143;35512 B09408.105;35525 B09408.125;35595 B09408.106;36393 B09408.135;36472 B09408.107;36496 B09408.126;36606 B09408.108;36400 B09408.140;36480 B09408.109;36501 B09408.127;36613 B09408.110;36685 B09408.136;36707 B09408.111;36719 B09408.128;36752 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-259959) 33554432, degreeTerms% "08101 1;08102 -1;25325 -1;25498 -1;25521 -1;25594 -1;29913 -1;30077 -1;30122 -1;30247 -1;29929 -1;30107 -1;30133 -1;30257 -1;34402 -1;34481 -1;34504 -1;34615 -1;35462 -1;35512 -1;35525 -1;35595 -1;36393 -1;36472 -1;36496 -1;36606 -1;36400 -1;36480 -1;36501 -1;36613 -1;36685 -1;36707 -1;36719 -1;36752 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (752237) 67108864, degreeTerms% "08107 1;08112 -1;17399 -1;17630 -1;20574 -2;20772 -2;24032 -1;24106 -1;25480 -1;25586 -1;30090 -2;30249 -2;34482 -1;34616 -1;25506 -1;25596 -1;30109 -2;30258 -2;34490 -1;34623 -1;35513 -1;35596 -1;36481 -2;36614 -2;36708 -1;36753 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08112 B09408.80;17399 B09408.81;17630 B09408.82;20574 B09408.83;20772 B09408.84;20574 B09408.85;20772 B09408.86;24032 B09408.87;24106 B09408.88;25480 B09408.89;25586 B09408.147;30090 B09408.91;30249 B09408.92;30090 B09408.93;30249 B09408.144;34482 B09408.95;34616 B09408.96;25506 B09408.97;25596 B09408.164;30109 B09408.99;30258 B09408.100;30109 B09408.101;30258 B09408.145;34490 B09408.103;34623 B09408.104;35513 B09408.105;35596 B09408.106;36481 B09408.107;36614 B09408.108;36481 B09408.109;36614 B09408.110;36708 B09408.111;36753 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3922349) 67108864, degreeTerms% "08107 1;08111 -1;17414 -1;17630 -1;20591 -2;20772 -2;24045 -1;24106 -1;25512 -1;25586 -1;30124 -2;30249 -2;34505 -1;34616 -1;25522 -1;25596 -1;30135 -2;30258 -2;34510 -1;34623 -1;35526 -1;35596 -1;36502 -2;36614 -2;36720 -1;36753 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08111 B09408.80;17414 B09408.113;17630 B09408.82;20591 B09408.114;20772 B09408.84;20591 B09408.115;20772 B09408.86;24045 B09408.116;24106 B09408.88;25512 B09408.117;25586 B09408.147;30124 B09408.118;30249 B09408.92;30124 B09408.119;30249 B09408.144;34505 B09408.120;34616 B09408.96;25522 B09408.121;25596 B09408.164;30135 B09408.122;30258 B09408.100;30135 B09408.123;30258 B09408.145;34510 B09408.124;34623 B09408.104;35526 B09408.125;35596 B09408.106;36502 B09408.126;36614 B09408.108;36502 B09408.127;36614 B09408.110;36720 B09408.128;36753 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (497305) 67108864, degreeTerms% "08107 1;08110 -1;20376 -1;20574 -1;20591 -1;20772 -1;23922 -1;24032 -1;24045 -1;24106 -1;29915 -1;30090 -1;30124 -1;30249 -1;34403 -1;34482 -1;34505 -1;34616 -1;29931 -1;30109 -1;30135 -1;30258 -1;34410 -1;34490 -1;34510 -1;34623 -1;36401 -1;36481 -1;36502 -1;36614 -1;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08110 B09408.146;20376 B09408.129;20574 B09408.83;20591 B09408.114;20772 B09408.84;23922 B09408.130;24032 B09408.87;24045 B09408.116;24106 B09408.88;29915 B09408.131;30090 B09408.91;30124 B09408.118;30249 B09408.92;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;29931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;34410 B09408.134;34490 B09408.103;34510 B09408.124;34623 B09408.104;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (497305) 67108864, degreeTerms% "08107 1;08110 -1;20376 -1;20574 -1;20591 -1;20772 -1;23922 -1;24032 -1;24045 -1;24106 -1;29915 -1;30090 -1;30124 -1;30249 -1;34403 -1;34482 -1;34505 -1;34616 -1;29931 -1;30109 -1;30135 -1;30258 -1;34410 -1;34490 -1;34510 -1;34623 -1;36401 -1;36481 -1;36502 -1;36614 -1;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08110 B09408.146;20376 B09408.129;20574 B09408.83;20591 B09408.114;20772 B09408.84;23922 B09408.130;24032 B09408.87;24045 B09408.116;24106 B09408.88;29915 B09408.131;30090 B09408.91;30124 B09408.118;30249 B09408.92;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;29931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;34410 B09408.134;34490 B09408.103;34510 B09408.124;34623 B09408.104;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1987383) 67108864, degreeTerms% "08107 1;08109 -1;25310 -1;25480 -1;25512 -1;25586 -1;29915 -2;30090 -2;30124 -2;30249 -2;34403 -1;34482 -1;34505 -1;34616 -1;35463 -1;35513 -1;35526 -1;35596 -1;36401 -2;36481 -2;36502 -2;36614 -2;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08109 B09408.80;25310 B09408.142;25480 B09408.89;25512 B09408.117;25586 B09408.147;29915 B09408.131;30090 B09408.91;30124 B09408.118;30249 B09408.92;29915 B09408.138;30090 B09408.93;30124 B09408.119;30249 B09408.144;34403 B09408.132;34482 B09408.95;34505 B09408.120;34616 B09408.96;35463 B09408.143;35513 B09408.105;35526 B09408.125;35596 B09408.106;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36401 B09408.140;36481 B09408.109;36502 B09408.127;36614 B09408.110;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08107 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1116051) 33554432, degreeTerms% "08107 1;08108 -1;25326 -1;25506 -1;25522 -1;25596 -1;29931 -2;30109 -2;30135 -2;30258 -2;34410 -1;34490 -1;34510 -1;34623 -1;35463 -1;35513 -1;35526 -1;35596 -1;36401 -2;36481 -2;36502 -2;36614 -2;36686 -1;36708 -1;36720 -1;36753 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08108 B09408.80;25326 B09408.148;25506 B09408.97;25522 B09408.121;25596 B09408.164;29931 B09408.133;30109 B09408.99;30135 B09408.122;30258 B09408.100;29931 B09408.139;30109 B09408.101;30135 B09408.123;30258 B09408.145;34410 B09408.134;34490 B09408.103;34510 B09408.124;34623 B09408.104;35463 B09408.143;35513 B09408.105;35526 B09408.125;35596 B09408.106;36401 B09408.135;36481 B09408.107;36502 B09408.126;36614 B09408.108;36401 B09408.140;36481 B09408.109;36502 B09408.127;36614 B09408.110;36686 B09408.136;36708 B09408.111;36720 B09408.128;36753 B09408.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (759051) 33554432, degreeTerms% "08113 1;08117 -1;17400 -1;17631 -1;20575 -2;20773 -2;24033 -1;24107 -1;25483 -2;25589 -2;30092 -4;30251 -4;34483 -2;34617 -2;35514 -1;35597 -1;36482 -2;36615 -2;36709 -1;36754 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08117 B09408.80;17400 B09408.81;17631 B09408.82;20575 B09408.83;20773 B09408.84;20575 B09408.85;20773 B09408.86;24033 B09408.87;24107 B09408.88;25483 B09408.89;25589 B09408.147;30092 B09408.91;30251 B09408.92;30092 B09408.93;30251 B09408.144;34483 B09408.95;34617 B09408.96;25483 B09408.97;25589 B09408.164;30092 B09408.99;30251 B09408.100;30092 B09408.101;30251 B09408.145;34483 B09408.103;34617 B09408.104;35514 B09408.105;35597 B09408.106;36482 B09408.107;36615 B09408.108;36482 B09408.109;36615 B09408.110;36709 B09408.111;36754 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (783235) 67108864, degreeTerms% "08113 1;08116 -1;17415 -1;17631 -1;20592 -2;20773 -2;24046 -1;24107 -1;25514 -2;25589 -2;30126 -4;30251 -4;34506 -2;34617 -2;35527 -1;35597 -1;36503 -2;36615 -2;36721 -1;36754 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08116 B09408.80;17415 B09408.113;17631 B09408.82;20592 B09408.114;20773 B09408.84;20592 B09408.115;20773 B09408.86;24046 B09408.116;24107 B09408.88;25514 B09408.117;25589 B09408.147;30126 B09408.118;30251 B09408.92;30126 B09408.119;30251 B09408.144;34506 B09408.120;34617 B09408.96;25514 B09408.121;25589 B09408.164;30126 B09408.122;30251 B09408.100;30126 B09408.123;30251 B09408.145;34506 B09408.124;34617 B09408.104;35527 B09408.125;35597 B09408.106;36503 B09408.126;36615 B09408.108;36503 B09408.127;36615 B09408.110;36721 B09408.128;36754 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-273481) 67108864, degreeTerms% "08113 1;08115 -1;20377 -1;20575 -1;20592 -1;20773 -1;23923 -1;24033 -1;24046 -1;24107 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -2;34483 -2;34506 -2;34617 -2;36402 -1;36482 -1;36503 -1;36615 -1;36687 -1;36709 -1;36721 -1;36754 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08115 B09408.146;20377 B09408.129;20575 B09408.83;20592 B09408.114;20773 B09408.84;23923 B09408.130;24033 B09408.87;24046 B09408.116;24107 B09408.88;29917 B09408.131;30092 B09408.91;30126 B09408.118;30251 B09408.92;34404 B09408.132;34483 B09408.95;34506 B09408.120;34617 B09408.96;29917 B09408.133;30092 B09408.99;30126 B09408.122;30251 B09408.100;34404 B09408.134;34483 B09408.103;34506 B09408.124;34617 B09408.104;36402 B09408.135;36482 B09408.107;36503 B09408.126;36615 B09408.108;36687 B09408.136;36709 B09408.111;36721 B09408.128;36754 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-273481) 67108864, degreeTerms% "08113 1;08115 -1;20377 -1;20575 -1;20592 -1;20773 -1;23923 -1;24033 -1;24046 -1;24107 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -2;34483 -2;34506 -2;34617 -2;36402 -1;36482 -1;36503 -1;36615 -1;36687 -1;36709 -1;36721 -1;36754 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08113 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1960877) 67108864, degreeTerms% "08113 1;08114 -1;25312 -1;25483 -1;25514 -1;25589 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -1;34483 -1;34506 -1;34617 -1;35464 -1;35514 -1;35527 -1;35597 -1;36402 -2;36482 -2;36503 -2;36615 -2;36687 -1;36709 -1;36721 -1;36754 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08114 B09408.141;25312 B09408.142;25483 B09408.89;25514 B09408.117;25589 B09408.147;29917 B09408.131;30092 B09408.91;30126 B09408.118;30251 B09408.92;29917 B09408.138;30092 B09408.93;30126 B09408.119;30251 B09408.144;34404 B09408.132;34483 B09408.95;34506 B09408.120;34617 B09408.96;35464 B09408.143;35514 B09408.105;35527 B09408.125;35597 B09408.106;36402 B09408.135;36482 B09408.107;36503 B09408.126;36615 B09408.108;36402 B09408.140;36482 B09408.109;36503 B09408.127;36615 B09408.110;36687 B09408.136;36709 B09408.111;36721 B09408.128;36754 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1960877) 67108864, degreeTerms% "08113 1;08114 -1;25312 -1;25483 -1;25514 -1;25589 -1;29917 -2;30092 -2;30126 -2;30251 -2;34404 -1;34483 -1;34506 -1;34617 -1;35464 -1;35514 -1;35527 -1;35597 -1;36402 -2;36482 -2;36503 -2;36615 -2;36687 -1;36709 -1;36721 -1;36754 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-793553) 67108864, degreeTerms% "08118 1;08122 -1;17403 -1;17632 -1;20578 -2;20774 -2;24035 -1;24108 -1;25484 -1;25590 -1;30094 -2;30252 -2;34485 -1;34618 -1;25509 -1;25597 -1;30113 -2;30259 -2;34493 -1;34624 -1;35516 -1;35598 -1;36485 -2;36616 -2;36713 -1;36755 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08122 B09408.149;17403 B09408.81;17632 B09408.82;20578 B09408.83;20774 B09408.84;20578 B09408.85;20774 B09408.86;24035 B09408.87;24108 B09408.88;25484 B09408.89;25590 B09408.147;30094 B09408.91;30252 B09408.92;30094 B09408.93;30252 B09408.144;34485 B09408.95;34618 B09408.96;25509 B09408.97;25597 B09408.164;30113 B09408.99;30259 B09408.100;30113 B09408.101;30259 B09408.145;34493 B09408.103;34624 B09408.104;35516 B09408.105;35598 B09408.106;36485 B09408.107;36616 B09408.108;36485 B09408.109;36616 B09408.110;36713 B09408.111;36755 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-793553) 67108864, degreeTerms% "08118 1;08122 -1;17403 -1;17632 -1;20578 -2;20774 -2;24035 -1;24108 -1;25484 -1;25590 -1;30094 -2;30252 -2;34485 -1;34618 -1;25509 -1;25597 -1;30113 -2;30259 -2;34493 -1;34624 -1;35516 -1;35598 -1;36485 -2;36616 -2;36713 -1;36755 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1062213) 67108864, degreeTerms% "08118 1;08121 -1;20378 -1;20578 -2;20774 -1;23924 -1;24035 -2;24108 -1;29918 -1;30094 -2;30252 -1;34405 -1;34485 -2;34618 -1;29932 -1;30113 -2;30259 -1;34411 -1;34493 -2;34624 -1;36403 -1;36485 -2;36616 -1;36688 -1;36713 -2;36755 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08121 B09408.146;20378 B09408.129;20578 B09408.83;20578 B09408.114;20774 B09408.84;23924 B09408.130;24035 B09408.87;24035 B09408.116;24108 B09408.88;29918 B09408.131;30094 B09408.91;30094 B09408.118;30252 B09408.92;34405 B09408.132;34485 B09408.95;34485 B09408.120;34618 B09408.96;29932 B09408.133;30113 B09408.99;30113 B09408.122;30259 B09408.100;34411 B09408.134;34493 B09408.103;34493 B09408.124;34624 B09408.104;36403 B09408.135;36485 B09408.107;36485 B09408.126;36616 B09408.108;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1062213) 67108864, degreeTerms% "08118 1;08121 -1;20378 -1;20578 -2;20774 -1;23924 -1;24035 -2;24108 -1;29918 -1;30094 -2;30252 -1;34405 -1;34485 -2;34618 -1;29932 -1;30113 -2;30259 -1;34411 -1;34493 -2;34624 -1;36403 -1;36485 -2;36616 -1;36688 -1;36713 -2;36755 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (84223) 4194304, degreeTerms% "08118 1;08120 -1;25313 -1;25484 -2;25590 -1;29918 -2;30094 -4;30252 -2;34405 -1;34485 -2;34618 -1;35465 -1;35516 -2;35598 -1;36403 -2;36485 -4;36616 -2;36688 -1;36713 -2;36755 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08120 B09408.80;25313 B09408.142;25484 B09408.89;25484 B09408.117;25590 B09408.147;29918 B09408.131;30094 B09408.91;30094 B09408.118;30252 B09408.92;29918 B09408.138;30094 B09408.93;30094 B09408.119;30252 B09408.144;34405 B09408.132;34485 B09408.95;34485 B09408.120;34618 B09408.96;35465 B09408.143;35516 B09408.105;35516 B09408.125;35598 B09408.106;36403 B09408.135;36485 B09408.107;36485 B09408.126;36616 B09408.108;36403 B09408.140;36485 B09408.109;36485 B09408.127;36616 B09408.110;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08118 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-979329) 33554432, degreeTerms% "08118 1;08119 -1;25327 -1;25509 -2;25597 -1;29932 -2;30113 -4;30259 -2;34411 -1;34493 -2;34624 -1;35465 -1;35516 -2;35598 -1;36403 -2;36485 -4;36616 -2;36688 -1;36713 -2;36755 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08119 B09408.80;25327 B09408.148;25509 B09408.97;25509 B09408.121;25597 B09408.164;29932 B09408.133;30113 B09408.99;30113 B09408.122;30259 B09408.100;29932 B09408.139;30113 B09408.101;30113 B09408.123;30259 B09408.145;34411 B09408.134;34493 B09408.103;34493 B09408.124;34624 B09408.104;35465 B09408.143;35516 B09408.105;35516 B09408.125;35598 B09408.106;36403 B09408.135;36485 B09408.107;36485 B09408.126;36616 B09408.108;36403 B09408.140;36485 B09408.109;36485 B09408.127;36616 B09408.110;36688 B09408.136;36713 B09408.111;36713 B09408.128;36755 B09408.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (788371) 16777216, degreeTerms% "08123 1;08126 -1;17404 -1;17633 -1;20579 -2;20775 -2;24036 -1;24109 -1;25486 -1;25593 -2;30096 -2;30254 -4;34486 -1;34619 -2;25507 -1;30111 -2;34492 -1;35517 -1;35599 -1;36486 -2;36617 -2;36714 -1;36756 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08126 B09408.165;17404 B09408.81;17633 B09408.82;20579 B09408.83;20775 B09408.84;20579 B09408.85;20775 B09408.86;24036 B09408.87;24109 B09408.88;25486 B09408.89;25593 B09408.147;30096 B09408.91;30254 B09408.92;30096 B09408.93;30254 B09408.144;34486 B09408.95;34619 B09408.96;25507 B09408.97;25593 B09408.166;30111 B09408.99;30254 B09408.167;30111 B09408.101;30254 B09408.153;34492 B09408.103;34619 B09408.168;35517 B09408.105;35599 B09408.106;36486 B09408.107;36617 B09408.108;36486 B09408.109;36617 B09408.110;36714 B09408.111;36756 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (788371) 16777216, degreeTerms% "08123 1;08126 -1;17404 -1;17633 -1;20579 -2;20775 -2;24036 -1;24109 -1;25507 -1;25593 -2;30111 -2;30254 -4;34492 -1;34619 -2;25486 -1;30096 -2;34486 -1;35517 -1;35599 -1;36486 -2;36617 -2;36714 -1;36756 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08126 B09408.165;17404 B09408.81;17633 B09408.82;20579 B09408.83;20775 B09408.84;20579 B09408.85;20775 B09408.86;24036 B09408.87;24109 B09408.88;25486 B09408.89;25593 B09408.147;30096 B09408.91;30254 B09408.92;30096 B09408.93;30254 B09408.144;34486 B09408.95;34619 B09408.96;25507 B09408.97;25593 B09408.166;30111 B09408.99;30254 B09408.167;30111 B09408.101;30254 B09408.153;34492 B09408.103;34619 B09408.168;35517 B09408.105;35599 B09408.106;36486 B09408.107;36617 B09408.108;36486 B09408.109;36617 B09408.110;36714 B09408.111;36756 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1845629) 67108864, degreeTerms% "08123 1;08125 -1;20379 -1;20579 -2;20775 -1;23925 -1;24036 -2;24109 -1;29920 -2;30096 -2;30111 -2;30254 -2;34406 -2;34486 -2;34492 -2;34619 -2;36404 -1;36486 -2;36617 -1;36689 -1;36714 -2;36756 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08125 B09408.146;20379 B09408.129;20579 B09408.83;20579 B09408.169;20775 B09408.84;23925 B09408.130;24036 B09408.87;24036 B09408.170;24109 B09408.88;29920 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;34406 B09408.132;34486 B09408.95;34492 B09408.120;34619 B09408.96;29920 B09408.171;30111 B09408.99;30096 B09408.122;30254 B09408.167;34406 B09408.172;34492 B09408.103;34486 B09408.124;34619 B09408.168;36404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36689 B09408.136;36714 B09408.111;36714 B09408.174;36756 B09408.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1845629) 67108864, degreeTerms% "08123 1;08125 -1;20379 -1;20579 -2;20775 -1;23925 -1;24036 -2;24109 -1;29920 -2;30096 -2;30111 -2;30254 -2;34406 -2;34486 -2;34492 -2;34619 -2;36404 -1;36486 -2;36617 -1;36689 -1;36714 -2;36756 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1830701) 67108864, degreeTerms% "08123 1;08124 -1;25315 -1;25486 -1;25507 -1;25593 -1;29920 -2;30096 -2;30111 -2;30254 -2;34406 -1;34486 -1;34492 -1;34619 -1;35466 -1;35517 -2;35599 -1;36404 -2;36486 -4;36617 -2;36689 -1;36714 -2;36756 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08124 B09408.165;25315 B09408.142;25486 B09408.89;25507 B09408.117;25593 B09408.147;29920 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;29920 B09408.138;30096 B09408.93;30111 B09408.119;30254 B09408.144;34406 B09408.132;34486 B09408.95;34492 B09408.120;34619 B09408.96;35466 B09408.143;35517 B09408.105;35517 B09408.175;35599 B09408.106;36404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36404 B09408.140;36486 B09408.109;36486 B09408.176;36617 B09408.110;36689 B09408.136;36714 B09408.111;36714 B09408.174;36756 B09408.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08123 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1830701) 67108864, degreeTerms% "08123 1;08124 -1;25315 -1;25507 -1;25486 -1;25593 -1;29920 -2;30111 -2;30096 -2;30254 -2;34406 -1;34492 -1;34486 -1;34619 -1;35466 -1;35517 -2;35599 -1;36404 -2;36486 -4;36617 -2;36689 -1;36714 -2;36756 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08124 B09408.165;25315 B09408.142;25486 B09408.89;25507 B09408.117;25593 B09408.147;29920 B09408.131;30096 B09408.91;30111 B09408.118;30254 B09408.92;29920 B09408.138;30096 B09408.93;30111 B09408.119;30254 B09408.144;34406 B09408.132;34486 B09408.95;34492 B09408.120;34619 B09408.96;35466 B09408.143;35517 B09408.105;35517 B09408.175;35599 B09408.106;36404 B09408.135;36486 B09408.107;36486 B09408.173;36617 B09408.108;36404 B09408.140;36486 B09408.109;36486 B09408.176;36617 B09408.110;36689 B09408.136;36714 B09408.111;36714 B09408.174;36756 B09408.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-377345) 67108864, degreeTerms% "08127 1;08132 -1;17405 -1;17634 -1;20580 -2;20776 -2;24037 -1;24110 -1;25488 -1;25595 -1;30098 -2;30256 -2;34489 -1;34622 -1;25511 -1;25598 -1;30115 -2;30261 -2;34496 -1;34627 -1;35520 -1;35602 -1;36490 -2;36621 -2;36715 -1;36757 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08132 B09408.80;17405 B09408.81;17634 B09408.82;20580 B09408.83;20776 B09408.84;20580 B09408.85;20776 B09408.86;24037 B09408.87;24110 B09408.88;25488 B09408.89;25595 B09408.147;30098 B09408.91;30256 B09408.92;30098 B09408.93;30256 B09408.144;34489 B09408.95;34622 B09408.96;25511 B09408.97;25598 B09408.98;30115 B09408.99;30261 B09408.100;30115 B09408.101;30261 B09408.145;34496 B09408.103;34627 B09408.104;35520 B09408.105;35602 B09408.106;36490 B09408.107;36621 B09408.108;36490 B09408.109;36621 B09408.110;36715 B09408.111;36757 B09408.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-139343) 8388608, degreeTerms% "08127 1;08131 -1;17416 -1;17634 -1;20593 -2;20776 -2;24047 -1;24110 -1;25516 -1;25595 -1;30128 -2;30256 -2;34509 -1;34622 -1;25524 -1;25598 -1;30137 -2;30261 -2;34513 -1;34627 -1;35530 -1;35602 -1;36507 -2;36621 -2;36722 -1;36757 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08131 B09408.80;17416 B09408.113;17634 B09408.82;20593 B09408.114;20776 B09408.84;20593 B09408.115;20776 B09408.86;24047 B09408.116;24110 B09408.88;25516 B09408.117;25595 B09408.147;30128 B09408.118;30256 B09408.92;30128 B09408.119;30256 B09408.144;34509 B09408.120;34622 B09408.96;25524 B09408.121;25598 B09408.98;30137 B09408.122;30261 B09408.100;30137 B09408.123;30261 B09408.145;34513 B09408.124;34627 B09408.104;35530 B09408.125;35602 B09408.106;36507 B09408.126;36621 B09408.108;36507 B09408.127;36621 B09408.110;36722 B09408.128;36757 B09408.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (749331) 67108864, degreeTerms% "08127 1;08130 -1;20380 -1;20580 -1;20593 -1;20776 -1;23926 -1;24037 -1;24047 -1;24110 -1;29922 -1;30098 -1;30128 -1;30256 -1;34409 -1;34489 -1;34509 -1;34622 -1;29934 -1;30115 -1;30137 -1;30261 -1;34414 -1;34496 -1;34513 -1;34627 -1;36408 -1;36490 -1;36507 -1;36621 -1;36690 -1;36715 -1;36722 -1;36757 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08130 B09408.146;20380 B09408.129;20580 B09408.83;20593 B09408.114;20776 B09408.84;23926 B09408.130;24037 B09408.87;24047 B09408.116;24110 B09408.88;29922 B09408.131;30098 B09408.91;30128 B09408.118;30256 B09408.92;34409 B09408.132;34489 B09408.95;34509 B09408.120;34622 B09408.96;29934 B09408.133;30115 B09408.99;30137 B09408.122;30261 B09408.100;34414 B09408.134;34496 B09408.103;34513 B09408.124;34627 B09408.104;36408 B09408.135;36490 B09408.107;36507 B09408.126;36621 B09408.108;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (749331) 67108864, degreeTerms% "08127 1;08130 -1;20380 -1;20580 -1;20593 -1;20776 -1;23926 -1;24037 -1;24047 -1;24110 -1;29922 -1;30098 -1;30128 -1;30256 -1;34409 -1;34489 -1;34509 -1;34622 -1;29934 -1;30115 -1;30137 -1;30261 -1;34414 -1;34496 -1;34513 -1;34627 -1;36408 -1;36490 -1;36507 -1;36621 -1;36690 -1;36715 -1;36722 -1;36757 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (70441) 4194304, degreeTerms% "08127 1;08129 -1;25317 -1;25488 -1;25516 -1;25595 -1;29922 -2;30098 -2;30128 -2;30256 -2;34409 -1;34489 -1;34509 -1;34622 -1;35469 -1;35520 -1;35530 -1;35602 -1;36408 -2;36490 -2;36507 -2;36621 -2;36690 -1;36715 -1;36722 -1;36757 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08129 B09408.80;25317 B09408.142;25488 B09408.89;25516 B09408.117;25595 B09408.147;29922 B09408.131;30098 B09408.91;30128 B09408.118;30256 B09408.92;29922 B09408.138;30098 B09408.93;30128 B09408.119;30256 B09408.144;34409 B09408.132;34489 B09408.95;34509 B09408.120;34622 B09408.96;35469 B09408.143;35520 B09408.105;35530 B09408.125;35602 B09408.106;36408 B09408.135;36490 B09408.107;36507 B09408.126;36621 B09408.108;36408 B09408.140;36490 B09408.109;36507 B09408.127;36621 B09408.110;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08127 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (535071) 67108864, degreeTerms% "08127 1;08128 -1;25329 -1;25511 -1;25524 -1;25598 -1;29934 -2;30115 -2;30137 -2;30261 -2;34414 -1;34496 -1;34513 -1;34627 -1;35469 -1;35520 -1;35530 -1;35602 -1;36408 -2;36490 -2;36507 -2;36621 -2;36690 -1;36715 -1;36722 -1;36757 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08128 B09408.80;25329 B09408.148;25511 B09408.97;25524 B09408.121;25598 B09408.98;29934 B09408.133;30115 B09408.99;30137 B09408.122;30261 B09408.100;29934 B09408.139;30115 B09408.101;30137 B09408.123;30261 B09408.145;34414 B09408.134;34496 B09408.103;34513 B09408.124;34627 B09408.104;35469 B09408.143;35520 B09408.105;35530 B09408.125;35602 B09408.106;36408 B09408.135;36490 B09408.107;36507 B09408.126;36621 B09408.108;36408 B09408.140;36490 B09408.109;36507 B09408.127;36621 B09408.110;36690 B09408.136;36715 B09408.111;36722 B09408.128;36757 B09408.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-673471) 67108864, degreeTerms% "08133 1;08136 -1;17417 -1;17635 -1;20595 -2;20777 -2;24049 -1;24111 -1;25527 -2;25599 -2;30142 -4;30264 -4;34520 -2;34634 -2;35534 -1;35606 -1;36514 -2;36628 -2;36723 -1;36758 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08136 B09408.149;17417 B09408.81;17635 B09408.82;20595 B09408.83;20777 B09408.84;20595 B09408.85;20777 B09408.86;24049 B09408.87;24111 B09408.88;25527 B09408.89;25599 B09408.90;30142 B09408.91;30264 B09408.92;30142 B09408.93;30264 B09408.144;34520 B09408.95;34634 B09408.96;25527 B09408.97;25599 B09408.98;30142 B09408.99;30264 B09408.100;30142 B09408.101;30264 B09408.145;34520 B09408.103;34634 B09408.104;35534 B09408.105;35606 B09408.106;36514 B09408.107;36628 B09408.108;36514 B09408.109;36628 B09408.110;36723 B09408.111;36758 B09408.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-673471) 67108864, degreeTerms% "08133 1;08136 -1;17417 -1;17635 -1;20595 -2;20777 -2;24049 -1;24111 -1;25527 -2;25599 -2;30142 -4;30264 -4;34520 -2;34634 -2;35534 -1;35606 -1;36514 -2;36628 -2;36723 -1;36758 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (248441) 67108864, degreeTerms% "08133 1;08135 -1;20382 -1;20595 -2;20777 -1;23928 -1;24049 -2;24111 -1;29939 -2;30142 -4;30264 -2;34421 -2;34520 -4;34634 -2;36415 -1;36514 -2;36628 -1;36691 -1;36723 -2;36758 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08135 B09408.146;20382 B09408.129;20595 B09408.83;20595 B09408.114;20777 B09408.84;23928 B09408.130;24049 B09408.87;24049 B09408.116;24111 B09408.88;29939 B09408.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;29939 B09408.133;30142 B09408.99;30142 B09408.122;30264 B09408.100;34421 B09408.134;34520 B09408.103;34520 B09408.124;34634 B09408.104;36415 B09408.135;36514 B09408.107;36514 B09408.126;36628 B09408.108;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (248441) 67108864, degreeTerms% "08133 1;08135 -1;20382 -1;20595 -2;20777 -1;23928 -1;24049 -2;24111 -1;29939 -2;30142 -4;30264 -2;34421 -2;34520 -4;34634 -2;36415 -1;36514 -2;36628 -1;36691 -1;36723 -2;36758 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (13567) 16777216, degreeTerms% "08133 1;08134 -1;25332 -1;25527 -2;25599 -1;29939 -2;30142 -4;30264 -2;34421 -1;34520 -2;34634 -1;35473 -1;35534 -2;35606 -1;36415 -2;36514 -4;36628 -2;36691 -1;36723 -2;36758 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08134 B09408.141;25332 B09408.142;25527 B09408.89;25527 B09408.117;25599 B09408.90;29939 B09408.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;29939 B09408.138;30142 B09408.93;30142 B09408.119;30264 B09408.144;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;35473 B09408.143;35534 B09408.105;35534 B09408.125;35606 B09408.106;36415 B09408.135;36514 B09408.107;36514 B09408.126;36628 B09408.108;36415 B09408.140;36514 B09408.109;36514 B09408.127;36628 B09408.110;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1022, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08133 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (13567) 16777216, degreeTerms% "08133 1;08134 -1;25332 -1;25527 -2;25599 -1;29939 -2;30142 -4;30264 -2;34421 -1;34520 -2;34634 -1;35473 -1;35534 -2;35606 -1;36415 -2;36514 -4;36628 -2;36691 -1;36723 -2;36758 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08134 B09408.141;25332 B09408.142;25527 B09408.89;25527 B09408.117;25599 B09408.90;29939 B09408.131;30142 B09408.91;30142 B09408.118;30264 B09408.92;29939 B09408.138;30142 B09408.93;30142 B09408.119;30264 B09408.144;34421 B09408.132;34520 B09408.95;34520 B09408.120;34634 B09408.96;35473 B09408.143;35534 B09408.105;35534 B09408.125;35606 B09408.106;36415 B09408.135;36514 B09408.107;36514 B09408.126;36628 B09408.108;36415 B09408.140;36514 B09408.109;36514 B09408.127;36628 B09408.110;36691 B09408.136;36723 B09408.111;36723 B09408.128;36758 B09408.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01022.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1532647) 67108864, degreeTerms% "08137 1;08140 -1;17418 -1;17636 -1;20598 -2;20779 -2;24053 -1;24113 -1;25528 -2;25601 -2;30145 -4;30266 -4;34521 -2;34635 -2;35535 -1;35607 -1;36515 -2;36629 -2;36724 -1;36759 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08140 B09408.177;17418 B09408.178;17636 B09408.179;20598 B09408.180;20779 B09408.181;20598 B09408.182;20779 B09408.183;24053 B09408.184;24113 B09408.185;25528 B09408.186;25601 B09408.187;30145 B09408.188;30266 B09408.189;30145 B09408.190;30266 B09408.191;34521 B09408.192;34635 B09408.193;25528 B09408.194;25601 B09408.195;30145 B09408.196;30266 B09408.197;30145 B09408.198;30266 B09408.199;34521 B09408.200;34635 B09408.201;35535 B09408.202;35607 B09408.203;36515 B09408.204;36629 B09408.205;36515 B09408.206;36629 B09408.207;36724 B09408.208;36759 B09408.209"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1532647) 67108864, degreeTerms% "08137 1;08140 -1;17418 -1;17636 -1;20598 -2;20779 -2;24053 -1;24113 -1;25528 -2;25601 -2;30145 -4;30266 -4;34521 -2;34635 -2;35535 -1;35607 -1;36515 -2;36629 -2;36724 -1;36759 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1606745) 67108864, degreeTerms% "08137 1;08139 -1;20385 -1;20598 -2;20779 -1;23932 -1;24053 -2;24113 -1;29942 -2;30145 -4;30266 -2;34422 -2;34521 -4;34635 -2;36416 -1;36515 -2;36629 -1;36692 -1;36724 -2;36759 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08139 B09408.210;20385 B09408.211;20598 B09408.180;20598 B09408.212;20779 B09408.181;23932 B09408.213;24053 B09408.184;24053 B09408.214;24113 B09408.185;29942 B09408.215;30145 B09408.188;30145 B09408.216;30266 B09408.189;34422 B09408.217;34521 B09408.192;34521 B09408.218;34635 B09408.193;29942 B09408.219;30145 B09408.196;30145 B09408.220;30266 B09408.197;34422 B09408.221;34521 B09408.200;34521 B09408.222;34635 B09408.201;36416 B09408.223;36515 B09408.204;36515 B09408.224;36629 B09408.205;36692 B09408.225;36724 B09408.208;36724 B09408.226;36759 B09408.209"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1606745) 67108864, degreeTerms% "08137 1;08139 -1;20385 -1;20598 -2;20779 -1;23932 -1;24053 -2;24113 -1;29942 -2;30145 -4;30266 -2;34422 -2;34521 -4;34635 -2;36416 -1;36515 -2;36629 -1;36692 -1;36724 -2;36759 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08137 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1324853) 67108864, degreeTerms% "08137 1;08138 -1;25333 -1;25528 -2;25601 -1;29942 -2;30145 -4;30266 -2;34422 -1;34521 -2;34635 -1;35474 -1;35535 -2;35607 -1;36416 -2;36515 -4;36629 -2;36692 -1;36724 -2;36759 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08138 B09408.227;25333 B09408.228;25528 B09408.186;25528 B09408.229;25601 B09408.187;29942 B09408.215;30145 B09408.188;30145 B09408.216;30266 B09408.189;29942 B09408.230;30145 B09408.190;30145 B09408.231;30266 B09408.191;34422 B09408.217;34521 B09408.192;34521 B09408.218;34635 B09408.193;35474 B09408.232;35535 B09408.202;35535 B09408.233;35607 B09408.203;36416 B09408.223;36515 B09408.204;36515 B09408.224;36629 B09408.205;36416 B09408.234;36515 B09408.206;36515 B09408.235;36629 B09408.207;36692 B09408.225;36724 B09408.208;36724 B09408.226;36759 B09408.209"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1324853) 67108864, degreeTerms% "08137 1;08138 -1;25333 -1;25528 -2;25601 -1;29942 -2;30145 -4;30266 -2;34422 -1;34521 -2;34635 -1;35474 -1;35535 -2;35607 -1;36416 -2;36515 -4;36629 -2;36692 -1;36724 -2;36759 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-364533) 33554432, degreeTerms% "08141 1;08146 -1;17419 -1;17637 -1;20599 -1;20780 -1;20600 -1;20781 -1;24054 -1;24114 -1;25530 -2;25602 -2;30146 -2;30267 -2;30149 -2;30268 -2;34523 -2;34637 -2;35537 -1;35609 -1;36517 -1;36631 -1;36518 -1;36632 -1;36726 -1;36761 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08146 B09408.236;17419 B09408.178;17637 B09408.179;20599 B09408.180;20780 B09408.181;20600 B09408.182;20781 B09408.183;24054 B09408.184;24114 B09408.185;25530 B09408.186;25602 B09408.237;30146 B09408.188;30267 B09408.189;30149 B09408.190;30268 B09408.238;34523 B09408.192;34637 B09408.193;25530 B09408.194;25602 B09408.239;30146 B09408.196;30267 B09408.197;30149 B09408.198;30268 B09408.240;34523 B09408.200;34637 B09408.201;35537 B09408.202;35609 B09408.203;36517 B09408.204;36631 B09408.205;36518 B09408.206;36632 B09408.207;36726 B09408.208;36761 B09408.209"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-830483) 67108864, degreeTerms% "08141 1;08145 -1;17422 -1;17637 -1;20603 -1;20780 -1;20604 -1;20781 -1;24057 -1;24114 -1;25534 -2;25602 -2;30151 -2;30267 -2;30153 -2;30268 -2;34526 -2;34637 -2;35539 -1;35609 -1;36520 -1;36631 -1;36521 -1;36632 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08145 B09408.236;17422 B09408.241;17637 B09408.179;20603 B09408.212;20780 B09408.181;20604 B09408.242;20781 B09408.183;24057 B09408.214;24114 B09408.185;25534 B09408.229;25602 B09408.237;30151 B09408.216;30267 B09408.189;30153 B09408.231;30268 B09408.238;34526 B09408.218;34637 B09408.193;25534 B09408.243;25602 B09408.239;30151 B09408.220;30267 B09408.197;30153 B09408.244;30268 B09408.240;34526 B09408.222;34637 B09408.201;35539 B09408.233;35609 B09408.203;36520 B09408.224;36631 B09408.205;36521 B09408.235;36632 B09408.207;36728 B09408.226;36761 B09408.209"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-657345) 67108864, degreeTerms% "08141 1;08144 -1;20386 -1;20599 -1;20603 -1;20780 -1;23933 -1;24054 -1;24057 -1;24114 -1;29943 -2;30146 -2;30151 -2;30267 -2;34423 -2;34523 -2;34526 -2;34637 -2;36417 -1;36517 -1;36520 -1;36631 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08144 B09408.236;20386 B09408.211;20599 B09408.180;20603 B09408.212;20780 B09408.181;23933 B09408.213;24054 B09408.184;24057 B09408.214;24114 B09408.185;29943 B09408.215;30146 B09408.188;30151 B09408.216;30267 B09408.189;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B09408.193;29943 B09408.219;30146 B09408.196;30151 B09408.220;30267 B09408.197;34423 B09408.221;34523 B09408.200;34526 B09408.222;34637 B09408.201;36417 B09408.223;36517 B09408.204;36520 B09408.224;36631 B09408.205;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-569625) 67108864, degreeTerms% "08141 1;08143 -1;20387 -1;20600 -1;20604 -1;20781 -1;23933 -1;24054 -1;24057 -1;24114 -1;29945 -2;30149 -2;30153 -2;30268 -2;34423 -2;34523 -2;34526 -2;34637 -2;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08143 B09408.236;20387 B09408.245;20600 B09408.182;20604 B09408.242;20781 B09408.183;23933 B09408.213;24054 B09408.184;24057 B09408.214;24114 B09408.185;29945 B09408.230;30149 B09408.190;30153 B09408.231;30268 B09408.238;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B09408.193;29945 B09408.246;30149 B09408.198;30153 B09408.244;30268 B09408.240;34423 B09408.221;34523 B09408.200;34526 B09408.222;34637 B09408.201;36418 B09408.234;36518 B09408.206;36521 B09408.235;36632 B09408.207;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08141 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-351075) 67108864, degreeTerms% "08141 1;08142 -1;25335 -1;25530 -1;25534 -1;25602 -1;29943 -1;30146 -1;30151 -1;30267 -1;29945 -1;30149 -1;30153 -1;30268 -1;34423 -1;34523 -1;34526 -1;34637 -1;35475 -1;35537 -1;35539 -1;35609 -1;36417 -1;36517 -1;36520 -1;36631 -1;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08142 B09408.227;25335 B09408.228;25530 B09408.186;25534 B09408.229;25602 B09408.237;29943 B09408.215;30146 B09408.188;30151 B09408.216;30267 B09408.189;29945 B09408.230;30149 B09408.190;30153 B09408.231;30268 B09408.238;34423 B09408.217;34523 B09408.192;34526 B09408.218;34637 B09408.193;35475 B09408.232;35537 B09408.202;35539 B09408.233;35609 B09408.203;36417 B09408.223;36517 B09408.204;36520 B09408.224;36631 B09408.205;36418 B09408.234;36518 B09408.206;36521 B09408.235;36632 B09408.207;36693 B09408.225;36726 B09408.208;36728 B09408.226;36761 B09408.209"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-351075) 67108864, degreeTerms% "08141 1;08142 -1;25335 -1;25530 -1;25534 -1;25602 -1;29943 -1;30146 -1;30151 -1;30267 -1;29945 -1;30149 -1;30153 -1;30268 -1;34423 -1;34523 -1;34526 -1;34637 -1;35475 -1;35537 -1;35539 -1;35609 -1;36417 -1;36517 -1;36520 -1;36631 -1;36418 -1;36518 -1;36521 -1;36632 -1;36693 -1;36726 -1;36728 -1;36761 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-119019) 67108864, degreeTerms% "08147 1;08152 -1;17420 -1;17638 -1;20602 -2;20782 -2;24056 -1;24115 -1;25529 -1;25602 -1;30148 -2;30268 -2;34524 -1;34638 -1;25532 -1;25603 -1;30150 -2;30269 -2;34525 -1;34639 -1;35538 -1;35610 -1;36519 -2;36633 -2;36727 -1;36762 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08152 B09408.236;17420 B09408.178;17638 B09408.179;20602 B09408.180;20782 B09408.181;20602 B09408.182;20782 B09408.183;24056 B09408.184;24115 B09408.185;25529 B09408.186;25602 B09408.187;30148 B09408.188;30268 B09408.189;30148 B09408.190;30268 B09408.191;34524 B09408.192;34638 B09408.193;25532 B09408.194;25603 B09408.195;30150 B09408.196;30269 B09408.197;30150 B09408.198;30269 B09408.199;34525 B09408.200;34639 B09408.201;35538 B09408.202;35610 B09408.203;36519 B09408.204;36633 B09408.205;36519 B09408.206;36633 B09408.207;36727 B09408.208;36762 B09408.209"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-142585) 33554432, degreeTerms% "08147 1;08151 -1;17423 -1;17638 -1;20605 -2;20782 -2;24058 -1;24115 -1;25533 -1;25602 -1;30152 -2;30268 -2;34527 -1;34638 -1;25535 -1;25603 -1;30154 -2;30269 -2;34528 -1;34639 -1;35540 -1;35610 -1;36522 -2;36633 -2;36729 -1;36762 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08151 B09408.236;17423 B09408.241;17638 B09408.179;20605 B09408.212;20782 B09408.181;20605 B09408.242;20782 B09408.183;24058 B09408.214;24115 B09408.185;25533 B09408.229;25602 B09408.187;30152 B09408.216;30268 B09408.189;30152 B09408.231;30268 B09408.191;34527 B09408.218;34638 B09408.193;25535 B09408.243;25603 B09408.195;30154 B09408.220;30269 B09408.197;30154 B09408.244;30269 B09408.199;34528 B09408.222;34639 B09408.201;35540 B09408.233;35610 B09408.203;36522 B09408.224;36633 B09408.205;36522 B09408.235;36633 B09408.207;36729 B09408.226;36762 B09408.209"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-550055) 67108864, degreeTerms% "08147 1;08150 -1;20388 -1;20602 -1;20605 -1;20782 -1;23934 -1;24056 -1;24058 -1;24115 -1;29944 -1;30148 -1;30152 -1;30268 -1;34424 -1;34524 -1;34527 -1;34638 -1;29946 -1;30150 -1;30154 -1;30269 -1;34425 -1;34525 -1;34528 -1;34639 -1;36419 -1;36519 -1;36522 -1;36633 -1;36694 -1;36727 -1;36729 -1;36762 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08150 B09408.210;20388 B09408.211;20602 B09408.180;20605 B09408.212;20782 B09408.181;23934 B09408.213;24056 B09408.184;24058 B09408.214;24115 B09408.185;29944 B09408.215;30148 B09408.188;30152 B09408.216;30268 B09408.189;34424 B09408.217;34524 B09408.192;34527 B09408.218;34638 B09408.193;29946 B09408.219;30150 B09408.196;30154 B09408.220;30269 B09408.197;34425 B09408.221;34525 B09408.200;34528 B09408.222;34639 B09408.201;36419 B09408.223;36519 B09408.204;36522 B09408.224;36633 B09408.205;36694 B09408.225;36727 B09408.208;36729 B09408.226;36762 B09408.209"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09584
end
