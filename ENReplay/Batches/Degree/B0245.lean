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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15552
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P024
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P056
public import ENReplay.Keys.P062
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010
public import ENReplay.Keys.P025
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P049
public import ENReplay.Keys.P055
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P063
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P073

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-64835) 8388608, degreeTerms% "13410 1;13412 -1;30751 -1;31547 -2;34426 -1;38188 -1;39353 -2;40588 -1;38217 -1;39356 -2;40590 -1;44152 -1;44237 -2;44577 -1;44299 -1;45633 -2;45734 -1;45661 -1;46233 -2;46303 -1;45674 -1;46234 -2;46304 -1;45762 -1;46323 -2;46355 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13412 B15552.126;30751 B15552.127;31547 B15552.85;31547 B15552.128;34426 B15552.86;38188 B15552.114;39353 B15552.87;39353 B15552.115;40588 B15552.88;38217 B15552.129;39356 B15552.89;39356 B15552.130;40590 B15552.90;44152 B15552.116;44237 B15552.91;44237 B15552.117;44577 B15552.92;44299 B15552.131;45633 B15552.101;45633 B15552.132;45734 B15552.102;45661 B15552.122;46233 B15552.103;46233 B15552.123;46303 B15552.104;45674 B15552.133;46234 B15552.105;46234 B15552.134;46304 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-218551) 33554432, degreeTerms% "13410 1;13411 -1;30774 -1;38208 -2;44166 -1;31573 -1;39396 -2;44263 -1;31584 -1;39417 -2;44277 -1;34452 -1;40614 -2;44590 -1;44299 -1;45633 -2;45734 -1;45661 -1;46233 -2;46303 -1;45674 -1;46234 -2;46304 -1;45762 -1;46323 -2;46355 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13411 B15552.126;30774 B15552.135;38208 B15552.93;38208 B15552.136;44166 B15552.94;31573 B15552.118;39396 B15552.95;39396 B15552.119;44263 B15552.96;31584 B15552.137;39417 B15552.97;39417 B15552.138;44277 B15552.98;34452 B15552.120;40614 B15552.99;40614 B15552.121;44590 B15552.100;44299 B15552.131;45633 B15552.101;45633 B15552.132;45734 B15552.102;45661 B15552.122;46233 B15552.103;46233 B15552.123;46303 B15552.104;45674 B15552.133;46234 B15552.105;46234 B15552.134;46304 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-37683) 4194304, degreeTerms% "13416 1;13419 -1;22851 -1;23937 -1;29039 -1;33886 -2;29057 -1;33898 -1;39808 -1;31550 -1;34429 -1;39358 -2;40591 -2;39370 -1;40600 -1;44239 -2;44578 -2;38191 -1;44154 -1;39400 -1;44267 -1;45644 -1;45746 -1;46235 -1;46305 -2;46240 -1;46314 -1;46356 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13419 B15552.145;22851 B15552.77;23937 B15552.78;29039 B15552.79;33886 B15552.80;29057 B15552.81;33898 B15552.82;33886 B15552.83;39808 B15552.84;31550 B15552.85;34429 B15552.86;39358 B15552.87;40591 B15552.88;39370 B15552.89;40600 B15552.90;44239 B15552.91;44578 B15552.92;38191 B15552.93;44154 B15552.94;39358 B15552.95;44239 B15552.96;39400 B15552.97;44267 B15552.98;40591 B15552.99;44578 B15552.100;45644 B15552.101;45746 B15552.102;46235 B15552.103;46305 B15552.104;46240 B15552.105;46314 B15552.106;46305 B15552.107;46356 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-499671) 67108864, degreeTerms% "13416 1;13418 -1;22872 -1;23937 -1;29057 -1;33886 -1;29078 -1;33898 -2;39808 -1;31574 -1;34429 -1;39400 -1;40591 -1;39408 -2;40600 -2;44267 -2;44578 -2;38227 -1;44154 -1;39370 -1;44239 -1;45662 -1;45746 -1;46240 -1;46305 -1;46252 -1;46314 -2;46356 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13418 B15552.145;22872 B15552.139;23937 B15552.78;29057 B15552.146;33886 B15552.80;29078 B15552.140;33898 B15552.82;33898 B15552.113;39808 B15552.84;31574 B15552.128;34429 B15552.86;39400 B15552.115;40591 B15552.88;39408 B15552.130;40600 B15552.90;44267 B15552.117;44578 B15552.92;38227 B15552.136;44154 B15552.94;39370 B15552.119;44239 B15552.96;39408 B15552.138;44267 B15552.98;40600 B15552.121;44578 B15552.100;45662 B15552.132;45746 B15552.102;46240 B15552.147;46305 B15552.104;46252 B15552.134;46314 B15552.106;46314 B15552.125;46356 B15552.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-37683) 4194304, degreeTerms% "13416 1;13419 -1;22851 -1;29039 -1;29057 -1;33886 -2;23937 -1;33898 -1;39808 -1;38191 -1;39358 -2;39400 -1;40591 -2;44154 -1;44239 -2;44267 -1;44578 -2;31550 -1;39370 -1;34429 -1;40600 -1;45644 -1;46235 -1;46240 -1;46305 -2;45746 -1;46314 -1;46356 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13419 B15552.145;22851 B15552.77;23937 B15552.78;29039 B15552.79;33886 B15552.80;29057 B15552.81;33898 B15552.82;33886 B15552.83;39808 B15552.84;31550 B15552.85;34429 B15552.86;39358 B15552.87;40591 B15552.88;39370 B15552.89;40600 B15552.90;44239 B15552.91;44578 B15552.92;38191 B15552.93;44154 B15552.94;39358 B15552.95;44239 B15552.96;39400 B15552.97;44267 B15552.98;40591 B15552.99;44578 B15552.100;45644 B15552.101;45746 B15552.102;46235 B15552.103;46305 B15552.104;46240 B15552.105;46314 B15552.106;46305 B15552.107;46356 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-499671) 67108864, degreeTerms% "13416 1;13418 -1;22872 -1;29057 -1;29078 -1;33898 -2;23937 -1;33886 -1;39808 -1;38227 -1;39370 -1;39408 -2;40600 -2;44154 -1;44239 -1;44267 -2;44578 -2;31574 -1;39400 -1;34429 -1;40591 -1;45662 -1;46240 -1;46252 -1;46314 -2;45746 -1;46305 -1;46356 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13418 B15552.145;22872 B15552.139;23937 B15552.78;29057 B15552.146;33886 B15552.80;29078 B15552.140;33898 B15552.82;33898 B15552.113;39808 B15552.84;31574 B15552.128;34429 B15552.86;39400 B15552.115;40591 B15552.88;39408 B15552.130;40600 B15552.90;44267 B15552.117;44578 B15552.92;38227 B15552.136;44154 B15552.94;39370 B15552.119;44239 B15552.96;39408 B15552.138;44267 B15552.98;40600 B15552.121;44578 B15552.100;45662 B15552.132;45746 B15552.102;46240 B15552.147;46305 B15552.104;46252 B15552.134;46314 B15552.106;46314 B15552.125;46356 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-661177) 67108864, degreeTerms% "13416 1;13417 -1;30765 -1;31550 -1;31574 -1;34429 -1;38191 -1;39358 -1;39400 -1;40591 -1;38227 -1;39370 -1;39408 -1;40600 -1;44154 -1;44239 -1;44267 -1;44578 -1;44311 -1;45644 -2;45662 -2;45746 -2;46235 -1;46240 -2;46305 -2;46252 -1;46314 -2;46356 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13417 B15552.145;30765 B15552.127;31550 B15552.85;31574 B15552.128;34429 B15552.86;38191 B15552.114;39358 B15552.87;39400 B15552.115;40591 B15552.88;38227 B15552.129;39370 B15552.89;39408 B15552.130;40600 B15552.90;44154 B15552.116;44239 B15552.91;44267 B15552.117;44578 B15552.92;44311 B15552.131;45644 B15552.101;45662 B15552.132;45746 B15552.102;45644 B15552.122;46235 B15552.103;46240 B15552.147;46305 B15552.104;45662 B15552.133;46240 B15552.105;46252 B15552.134;46314 B15552.106;45746 B15552.124;46305 B15552.107;46314 B15552.125;46356 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-661177) 67108864, degreeTerms% "13416 1;13417 -1;30765 -1;38191 -1;38227 -1;44154 -1;31550 -1;39358 -1;39370 -1;44239 -1;31574 -1;39400 -1;39408 -1;44267 -1;34429 -1;40591 -1;40600 -1;44578 -1;44311 -1;45644 -2;45662 -2;45746 -2;46235 -1;46240 -2;46305 -2;46252 -1;46314 -2;46356 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13417 B15552.145;30765 B15552.127;31550 B15552.85;31574 B15552.128;34429 B15552.86;38191 B15552.114;39358 B15552.87;39400 B15552.115;40591 B15552.88;38227 B15552.129;39370 B15552.89;39408 B15552.130;40600 B15552.90;44154 B15552.116;44239 B15552.91;44267 B15552.117;44578 B15552.92;44311 B15552.131;45644 B15552.101;45662 B15552.132;45746 B15552.102;45644 B15552.122;46235 B15552.103;46240 B15552.147;46305 B15552.104;45662 B15552.133;46240 B15552.105;46252 B15552.134;46314 B15552.106;45746 B15552.124;46305 B15552.107;46314 B15552.125;46356 B15552.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-442169) 33554432, degreeTerms% "13420 1;13425 -1;22852 -1;23938 -1;29041 -2;33887 -2;33890 -1;39809 -1;31551 -1;34430 -1;39359 -2;40592 -2;44240 -1;44579 -1;38192 -1;44157 -1;39362 -2;44243 -2;40594 -1;44581 -1;45645 -1;45747 -1;46236 -2;46306 -2;46308 -1;46357 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13425 B15552.126;22852 B15552.77;23938 B15552.78;29041 B15552.79;33887 B15552.80;29041 B15552.81;33887 B15552.82;33890 B15552.83;39809 B15552.84;31551 B15552.85;34430 B15552.86;39359 B15552.87;40592 B15552.88;39359 B15552.89;40592 B15552.90;44240 B15552.91;44579 B15552.92;38192 B15552.93;44157 B15552.94;39362 B15552.95;44243 B15552.96;39362 B15552.97;44243 B15552.98;40594 B15552.99;44581 B15552.100;45645 B15552.101;45747 B15552.102;46236 B15552.103;46306 B15552.104;46236 B15552.105;46306 B15552.106;46308 B15552.107;46357 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-465599) 67108864, degreeTerms% "13420 1;13424 -1;22873 -1;23938 -1;29063 -2;33887 -2;33901 -1;39809 -1;31575 -1;34430 -1;39401 -2;40592 -2;44268 -1;44579 -1;38229 -1;44157 -1;39374 -2;44243 -2;40603 -1;44581 -1;45663 -1;45747 -1;46243 -2;46306 -2;46316 -1;46357 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13424 B15552.126;22873 B15552.139;23938 B15552.78;29063 B15552.146;33887 B15552.80;29063 B15552.148;33887 B15552.82;33901 B15552.113;39809 B15552.84;31575 B15552.128;34430 B15552.86;39401 B15552.115;40592 B15552.88;39401 B15552.130;40592 B15552.90;44268 B15552.117;44579 B15552.92;38229 B15552.136;44157 B15552.94;39374 B15552.119;44243 B15552.96;39374 B15552.138;44243 B15552.98;40603 B15552.121;44581 B15552.100;45663 B15552.132;45747 B15552.102;46243 B15552.147;46306 B15552.104;46243 B15552.149;46306 B15552.106;46316 B15552.125;46357 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-253409) 33554432, degreeTerms% "13420 1;13423 -1;22855 -1;29041 -1;29063 -1;33887 -1;23940 -1;33890 -1;33901 -1;39809 -1;38198 -1;39359 -1;39401 -1;40592 -1;44155 -1;44240 -1;44268 -1;44579 -1;31554 -1;39362 -1;39374 -1;44243 -1;34433 -1;40594 -1;40603 -1;44581 -1;45647 -1;46236 -1;46243 -1;46306 -1;45749 -1;46308 -1;46316 -1;46357 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13423 B15552.142;22855 B15552.110;29041 B15552.79;29063 B15552.146;33887 B15552.80;23940 B15552.112;33890 B15552.83;33901 B15552.113;39809 B15552.84;38198 B15552.114;39359 B15552.87;39401 B15552.115;40592 B15552.88;44155 B15552.116;44240 B15552.91;44268 B15552.117;44579 B15552.92;31554 B15552.118;39362 B15552.95;39374 B15552.119;44243 B15552.96;34433 B15552.120;40594 B15552.99;40603 B15552.121;44581 B15552.100;45647 B15552.122;46236 B15552.103;46243 B15552.147;46306 B15552.104;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-253409) 33554432, degreeTerms% "13420 1;13423 -1;22855 -1;29041 -1;29063 -1;33887 -1;23940 -1;33890 -1;33901 -1;39809 -1;38198 -1;39359 -1;39401 -1;40592 -1;44155 -1;44240 -1;44268 -1;44579 -1;31554 -1;39362 -1;39374 -1;44243 -1;34433 -1;40594 -1;40603 -1;44581 -1;45647 -1;46236 -1;46243 -1;46306 -1;45749 -1;46308 -1;46316 -1;46357 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-188091) 8388608, degreeTerms% "13420 1;13422 -1;30766 -1;31551 -1;31575 -1;34430 -1;38198 -2;39359 -2;39401 -2;40592 -2;44155 -1;44240 -1;44268 -1;44579 -1;44312 -1;45645 -1;45663 -1;45747 -1;45647 -2;46236 -2;46243 -2;46306 -2;45749 -1;46308 -1;46316 -1;46357 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13422 B15552.126;30766 B15552.127;31551 B15552.85;31575 B15552.128;34430 B15552.86;38198 B15552.114;39359 B15552.87;39401 B15552.115;40592 B15552.88;38198 B15552.129;39359 B15552.89;39401 B15552.130;40592 B15552.90;44155 B15552.116;44240 B15552.91;44268 B15552.117;44579 B15552.92;44312 B15552.131;45645 B15552.101;45663 B15552.132;45747 B15552.102;45647 B15552.122;46236 B15552.103;46243 B15552.147;46306 B15552.104;45647 B15552.133;46236 B15552.105;46243 B15552.149;46306 B15552.106;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-713665) 67108864, degreeTerms% "13420 1;13421 -1;30768 -1;38192 -1;38229 -1;44157 -1;31554 -2;39362 -2;39374 -2;44243 -2;34433 -1;40594 -1;40603 -1;44581 -1;44312 -1;45645 -1;45663 -1;45747 -1;45647 -2;46236 -2;46243 -2;46306 -2;45749 -1;46308 -1;46316 -1;46357 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13421 B15552.126;30768 B15552.135;38192 B15552.93;38229 B15552.136;44157 B15552.94;31554 B15552.118;39362 B15552.95;39374 B15552.119;44243 B15552.96;31554 B15552.137;39362 B15552.97;39374 B15552.138;44243 B15552.98;34433 B15552.120;40594 B15552.99;40603 B15552.121;44581 B15552.100;44312 B15552.131;45645 B15552.101;45663 B15552.132;45747 B15552.102;45647 B15552.122;46236 B15552.103;46243 B15552.147;46306 B15552.104;45647 B15552.133;46236 B15552.105;46243 B15552.149;46306 B15552.106;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-478767) 67108864, degreeTerms% "13426 1;13432 -1;22853 -1;23939 -1;29042 -1;33889 -1;29058 -1;33900 -1;33895 -1;39811 -1;31553 -1;34432 -1;39361 -1;40593 -1;39372 -1;40602 -1;44242 -1;44580 -1;38183 -1;44161 -1;39365 -1;44248 -1;39403 -1;44272 -1;40597 -1;44585 -1;45646 -1;45748 -1;46237 -1;46307 -1;46241 -1;46315 -1;46312 -1;46358 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13432 B15552.126;22853 B15552.77;23939 B15552.78;29042 B15552.79;33889 B15552.80;29058 B15552.81;33900 B15552.82;33895 B15552.83;39811 B15552.84;31553 B15552.85;34432 B15552.86;39361 B15552.87;40593 B15552.88;39372 B15552.89;40602 B15552.90;44242 B15552.91;44580 B15552.92;38183 B15552.93;44161 B15552.94;39365 B15552.95;44248 B15552.96;39403 B15552.97;44272 B15552.98;40597 B15552.99;44585 B15552.100;45646 B15552.101;45748 B15552.102;46237 B15552.103;46307 B15552.104;46241 B15552.105;46315 B15552.106;46312 B15552.107;46358 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-578565) 67108864, degreeTerms% "13426 1;13431 -1;22874 -1;23939 -1;29065 -1;33889 -1;29079 -1;33900 -1;33907 -1;39811 -1;31576 -1;34432 -1;39402 -1;40593 -1;39409 -1;40602 -1;44269 -1;44580 -1;38218 -1;44161 -1;39379 -1;44248 -1;39413 -1;44272 -1;40609 -1;44585 -1;45664 -1;45748 -1;46246 -1;46307 -1;46253 -1;46315 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13431 B15552.126;22874 B15552.139;23939 B15552.78;29065 B15552.146;33889 B15552.80;29079 B15552.140;33900 B15552.82;33907 B15552.113;39811 B15552.84;31576 B15552.128;34432 B15552.86;39402 B15552.115;40593 B15552.88;39409 B15552.130;40602 B15552.90;44269 B15552.117;44580 B15552.92;38218 B15552.136;44161 B15552.94;39379 B15552.119;44248 B15552.96;39413 B15552.138;44272 B15552.98;40609 B15552.121;44585 B15552.100;45664 B15552.132;45748 B15552.102;46246 B15552.147;46307 B15552.104;46253 B15552.134;46315 B15552.106;46320 B15552.125;46358 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-8375) 1048576, degreeTerms% "13426 1;13430 -1;22859 -1;29042 -1;29065 -1;33889 -1;23944 -1;33895 -1;33907 -1;39811 -1;38199 -1;39361 -1;39402 -1;40593 -1;44156 -1;44242 -1;44269 -1;44580 -1;31557 -1;39365 -1;39379 -1;44248 -1;34437 -1;40597 -1;40609 -1;44585 -1;45652 -1;46237 -1;46246 -1;46307 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13430 B15552.126;22859 B15552.110;29042 B15552.79;29065 B15552.146;33889 B15552.80;23944 B15552.112;33895 B15552.83;33907 B15552.113;39811 B15552.84;38199 B15552.114;39361 B15552.87;39402 B15552.115;40593 B15552.88;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;31557 B15552.118;39365 B15552.95;39379 B15552.119;44248 B15552.96;34437 B15552.120;40597 B15552.99;40609 B15552.121;44585 B15552.100;45652 B15552.122;46237 B15552.103;46246 B15552.147;46307 B15552.104;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-329605) 67108864, degreeTerms% "13426 1;13429 -1;22876 -1;29058 -1;29079 -1;33900 -1;23944 -1;33895 -1;33907 -1;39811 -1;38228 -1;39372 -1;39409 -1;40602 -1;44156 -1;44242 -1;44269 -1;44580 -1;31577 -1;39403 -1;39413 -1;44272 -1;34437 -1;40597 -1;40609 -1;44585 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13429 B15552.126;22876 B15552.141;29058 B15552.81;29079 B15552.140;33900 B15552.82;23944 B15552.112;33895 B15552.83;33907 B15552.113;39811 B15552.84;38228 B15552.129;39372 B15552.89;39409 B15552.130;40602 B15552.90;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;31577 B15552.137;39403 B15552.97;39413 B15552.138;44272 B15552.98;34437 B15552.120;40597 B15552.99;40609 B15552.121;44585 B15552.100;45667 B15552.133;46241 B15552.105;46253 B15552.134;46315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-686269) 67108864, degreeTerms% "13426 1;13428 -1;30767 -1;31553 -1;31576 -1;34432 -1;38199 -1;39361 -1;39402 -1;40593 -1;38228 -1;39372 -1;39409 -1;40602 -1;44156 -1;44242 -1;44269 -1;44580 -1;44300 -1;45646 -1;45664 -1;45748 -1;45652 -1;46237 -1;46246 -1;46307 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13428 B15552.126;30767 B15552.127;31553 B15552.85;31576 B15552.128;34432 B15552.86;38199 B15552.114;39361 B15552.87;39402 B15552.115;40593 B15552.88;38228 B15552.129;39372 B15552.89;39409 B15552.130;40602 B15552.90;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;44300 B15552.143;45646 B15552.101;45664 B15552.132;45748 B15552.102;45652 B15552.122;46237 B15552.103;46246 B15552.147;46307 B15552.104;45667 B15552.133;46241 B15552.105;46253 B15552.134;46315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-148091) 8388608, degreeTerms% "13426 1;13427 -1;30752 -1;38183 -1;38218 -1;44161 -1;31557 -1;39365 -1;39379 -1;44248 -1;31577 -1;39403 -1;39413 -1;44272 -1;34437 -1;40597 -1;40609 -1;44585 -1;44300 -1;45646 -1;45664 -1;45748 -1;45652 -1;46237 -1;46246 -1;46307 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13427 B15552.126;30752 B15552.135;38183 B15552.93;38218 B15552.136;44161 B15552.94;31557 B15552.118;39365 B15552.95;39379 B15552.119;44248 B15552.96;31577 B15552.137;39403 B15552.97;39413 B15552.138;44272 B15552.98;34437 B15552.120;40597 B15552.99;40609 B15552.121;44585 B15552.100;44300 B15552.143;45646 B15552.101;45664 B15552.132;45748 B15552.102;45652 B15552.122;46237 B15552.103;46246 B15552.147;46307 B15552.104;45667 B15552.133;46241 B15552.105;46253 B15552.134;46315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;23941 -1;29044 -1;33891 -3;29060 -1;39812 -1;31555 -1;34434 -1;39363 -2;40595 -3;39373 -2;44244 -3;44582 -2;38200 -1;44158 -1;45648 -1;45750 -1;46238 -1;46309 -3;46242 -1;46359 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;23941 -1;29060 -1;33891 -3;29044 -1;39812 -1;31555 -1;34434 -1;39373 -2;40595 -3;39363 -2;44244 -3;44582 -2;38200 -1;44158 -1;45648 -1;45750 -1;46242 -1;46309 -3;46238 -1;46359 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;29044 -1;29060 -1;33891 -3;23941 -1;39812 -1;38200 -1;39363 -2;39373 -2;40595 -3;44158 -1;44244 -3;44582 -2;31555 -1;34434 -1;45648 -1;46238 -1;46242 -1;46309 -3;45750 -1;46359 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;29060 -1;29044 -1;33891 -3;23941 -1;39812 -1;38200 -1;39373 -2;39363 -2;40595 -3;44158 -1;44244 -3;44582 -2;31555 -1;34434 -1;45648 -1;46242 -1;46238 -1;46309 -3;45750 -1;46359 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-958449) 67108864, degreeTerms% "13433 1;13434 -1;30769 -1;31555 -2;34434 -1;38200 -2;39363 -2;39373 -2;40595 -2;44158 -1;44244 -2;44582 -1;44313 -1;45648 -4;45750 -2;46238 -2;46242 -2;46309 -4;46359 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13434 B15552.145;30769 B15552.127;31555 B15552.85;31555 B15552.155;34434 B15552.86;38200 B15552.114;39363 B15552.87;39373 B15552.115;40595 B15552.88;38200 B15552.156;39373 B15552.89;39363 B15552.130;40595 B15552.152;44158 B15552.116;44244 B15552.91;44244 B15552.157;44582 B15552.92;44313 B15552.131;45648 B15552.101;45648 B15552.158;45750 B15552.102;45648 B15552.122;46238 B15552.103;46242 B15552.123;46309 B15552.104;45648 B15552.159;46242 B15552.105;46238 B15552.134;46309 B15552.154;45750 B15552.124;46309 B15552.107;46309 B15552.160;46359 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-958449) 67108864, degreeTerms% "13433 1;13434 -1;30769 -1;38200 -2;44158 -1;31555 -2;39363 -2;39373 -2;44244 -2;34434 -1;40595 -2;44582 -1;44313 -1;45648 -4;45750 -2;46238 -2;46242 -2;46309 -4;46359 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13434 B15552.145;30769 B15552.127;31555 B15552.85;31555 B15552.155;34434 B15552.86;38200 B15552.114;39363 B15552.87;39373 B15552.115;40595 B15552.88;38200 B15552.156;39373 B15552.89;39363 B15552.130;40595 B15552.152;44158 B15552.116;44244 B15552.91;44244 B15552.157;44582 B15552.92;44313 B15552.131;45648 B15552.101;45648 B15552.158;45750 B15552.102;45648 B15552.122;46238 B15552.103;46242 B15552.123;46309 B15552.104;45648 B15552.159;46242 B15552.105;46238 B15552.134;46309 B15552.154;45750 B15552.124;46309 B15552.107;46309 B15552.160;46359 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-567337) 67108864, degreeTerms% "13436 1;13442 -1;22857 -1;23942 -1;29045 -1;33893 -1;29064 -1;33903 -1;33897 -1;39814 -1;31556 -1;34436 -1;39364 -1;40596 -1;39375 -1;40605 -1;44245 -1;44583 -1;38195 -1;44162 -1;39368 -1;44250 -1;39406 -1;44274 -1;40599 -1;44587 -1;45649 -1;45751 -1;46239 -1;46310 -1;46244 -1;46317 -1;46313 -1;46360 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13442 B15552.126;22857 B15552.77;23942 B15552.78;29045 B15552.79;33893 B15552.80;29064 B15552.81;33903 B15552.82;33897 B15552.83;39814 B15552.84;31556 B15552.85;34436 B15552.86;39364 B15552.87;40596 B15552.88;39375 B15552.89;40605 B15552.90;44245 B15552.91;44583 B15552.92;38195 B15552.93;44162 B15552.94;39368 B15552.95;44250 B15552.96;39406 B15552.97;44274 B15552.98;40599 B15552.99;44587 B15552.100;45649 B15552.101;45751 B15552.102;46239 B15552.103;46310 B15552.104;46244 B15552.105;46317 B15552.106;46313 B15552.107;46360 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1932935) 67108864, degreeTerms% "13436 1;13441 -1;22863 -1;23942 -1;29061 -1;33893 -1;29070 -1;33903 -1;33905 -1;39814 -1;31569 -1;34436 -1;39392 -1;40596 -1;39393 -1;40605 -1;44261 -1;44583 -1;38189 -1;44162 -1;39376 -1;44250 -1;39410 -1;44274 -1;40606 -1;44587 -1;45656 -1;45751 -1;46245 -1;46310 -1;46248 -1;46317 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13441 B15552.126;22863 B15552.139;23942 B15552.78;29061 B15552.146;33893 B15552.80;29070 B15552.140;33903 B15552.82;33905 B15552.113;39814 B15552.84;31569 B15552.128;34436 B15552.86;39392 B15552.115;40596 B15552.88;39393 B15552.130;40605 B15552.90;44261 B15552.117;44583 B15552.92;38189 B15552.136;44162 B15552.94;39376 B15552.119;44250 B15552.96;39410 B15552.138;44274 B15552.98;40606 B15552.121;44587 B15552.100;45656 B15552.132;45751 B15552.102;46245 B15552.147;46310 B15552.104;46248 B15552.134;46317 B15552.106;46319 B15552.125;46360 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3975069) 67108864, degreeTerms% "13436 1;13440 -1;22860 -1;29045 -1;29061 -1;33893 -1;23945 -1;33897 -1;33905 -1;39814 -1;38201 -1;39364 -1;39392 -1;40596 -1;44159 -1;44245 -1;44261 -1;44583 -1;31558 -1;39368 -1;39376 -1;44250 -1;34438 -1;40599 -1;40606 -1;44587 -1;45653 -1;46239 -1;46245 -1;46310 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13440 B15552.126;22860 B15552.110;29045 B15552.79;29061 B15552.146;33893 B15552.80;23945 B15552.112;33897 B15552.83;33905 B15552.113;39814 B15552.84;38201 B15552.114;39364 B15552.87;39392 B15552.115;40596 B15552.88;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;31558 B15552.118;39368 B15552.95;39376 B15552.119;44250 B15552.96;34438 B15552.120;40599 B15552.99;40606 B15552.121;44587 B15552.100;45653 B15552.122;46239 B15552.103;46245 B15552.147;46310 B15552.104;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1075153) 33554432, degreeTerms% "13436 1;13439 -1;22877 -1;29064 -1;29070 -1;33903 -1;23945 -1;33897 -1;33905 -1;39814 -1;38230 -1;39375 -1;39393 -1;40605 -1;44159 -1;44245 -1;44261 -1;44583 -1;31578 -1;39406 -1;39410 -1;44274 -1;34438 -1;40599 -1;40606 -1;44587 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13439 B15552.126;22877 B15552.141;29064 B15552.81;29070 B15552.140;33903 B15552.82;23945 B15552.112;33897 B15552.83;33905 B15552.113;39814 B15552.84;38230 B15552.129;39375 B15552.89;39393 B15552.130;40605 B15552.90;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;31578 B15552.137;39406 B15552.97;39410 B15552.138;44274 B15552.98;34438 B15552.120;40599 B15552.99;40606 B15552.121;44587 B15552.100;45668 B15552.133;46244 B15552.105;46248 B15552.134;46317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32741) 16777216, degreeTerms% "13436 1;13438 -1;30770 -1;31556 -1;31569 -1;34436 -1;38201 -1;39364 -1;39392 -1;40596 -1;38230 -1;39375 -1;39393 -1;40605 -1;44159 -1;44245 -1;44261 -1;44583 -1;44301 -1;45649 -1;45656 -1;45751 -1;45653 -1;46239 -1;46245 -1;46310 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13438 B15552.126;30770 B15552.127;31556 B15552.85;31569 B15552.128;34436 B15552.86;38201 B15552.114;39364 B15552.87;39392 B15552.115;40596 B15552.88;38230 B15552.129;39375 B15552.89;39393 B15552.130;40605 B15552.90;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;44301 B15552.161;45649 B15552.101;45656 B15552.132;45751 B15552.102;45653 B15552.122;46239 B15552.103;46245 B15552.147;46310 B15552.104;45668 B15552.133;46244 B15552.105;46248 B15552.134;46317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-283835) 8388608, degreeTerms% "13436 1;13437 -1;30753 -1;38195 -1;38189 -1;44162 -1;31558 -1;39368 -1;39376 -1;44250 -1;31578 -1;39406 -1;39410 -1;44274 -1;34438 -1;40599 -1;40606 -1;44587 -1;44301 -1;45649 -1;45656 -1;45751 -1;45653 -1;46239 -1;46245 -1;46310 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13437 B15552.126;30753 B15552.162;38195 B15552.93;38189 B15552.136;44162 B15552.94;31558 B15552.118;39368 B15552.95;39376 B15552.119;44250 B15552.96;31578 B15552.137;39406 B15552.97;39410 B15552.138;44274 B15552.98;34438 B15552.120;40599 B15552.99;40606 B15552.121;44587 B15552.100;44301 B15552.161;45649 B15552.101;45656 B15552.132;45751 B15552.102;45653 B15552.122;46239 B15552.103;46245 B15552.147;46310 B15552.104;45668 B15552.133;46244 B15552.105;46248 B15552.134;46317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-410155) 67108864, degreeTerms% "13443 1;13448 -1;22861 -1;23946 -1;29066 -2;33916 -2;33926 -1;39821 -1;31568 -1;34448 -1;39391 -2;40611 -2;44260 -1;44588 -1;38182 -1;44172 -1;39421 -2;44290 -2;40616 -1;44596 -1;45655 -1;45757 -1;46247 -2;46321 -2;46329 -1;46361 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13448 B15552.126;22861 B15552.77;23946 B15552.78;29066 B15552.79;33916 B15552.80;29066 B15552.81;33916 B15552.82;33926 B15552.83;39821 B15552.84;31568 B15552.85;34448 B15552.86;39391 B15552.87;40611 B15552.88;39391 B15552.89;40611 B15552.90;44260 B15552.91;44588 B15552.92;38182 B15552.93;44172 B15552.94;39421 B15552.95;44290 B15552.96;39421 B15552.97;44290 B15552.98;40616 B15552.99;44596 B15552.100;45655 B15552.101;45757 B15552.102;46247 B15552.103;46321 B15552.104;46247 B15552.105;46321 B15552.106;46329 B15552.107;46361 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-71405) 16777216, degreeTerms% "13443 1;13447 -1;22878 -1;23946 -1;29080 -2;33916 -2;33931 -1;39821 -1;31581 -1;34448 -1;39415 -2;40611 -2;44276 -1;44588 -1;38215 -1;44172 -1;39433 -2;44290 -2;40623 -1;44596 -1;45670 -1;45757 -1;46254 -2;46321 -2;46331 -1;46361 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13447 B15552.126;22878 B15552.139;23946 B15552.78;29080 B15552.111;33916 B15552.80;29080 B15552.140;33916 B15552.82;33931 B15552.113;39821 B15552.84;31581 B15552.128;34448 B15552.86;39415 B15552.115;40611 B15552.88;39415 B15552.130;40611 B15552.90;44276 B15552.117;44588 B15552.92;38215 B15552.136;44172 B15552.94;39433 B15552.119;44290 B15552.96;39433 B15552.138;44290 B15552.98;40623 B15552.121;44596 B15552.100;45670 B15552.132;45757 B15552.102;46254 B15552.123;46321 B15552.104;46254 B15552.134;46321 B15552.106;46331 B15552.125;46361 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-252075) 67108864, degreeTerms% "13443 1;13446 -1;22883 -1;29066 -1;29080 -1;33916 -1;23954 -1;33926 -1;33931 -1;39821 -1;38231 -1;39391 -1;39415 -1;40611 -1;44164 -1;44260 -1;44276 -1;44588 -1;31585 -1;39421 -1;39433 -1;44290 -1;34453 -1;40616 -1;40623 -1;44596 -1;45682 -1;46247 -1;46254 -1;46321 -1;45770 -1;46329 -1;46331 -1;46361 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13446 B15552.142;22883 B15552.110;29066 B15552.79;29080 B15552.111;33916 B15552.80;23954 B15552.112;33926 B15552.83;33931 B15552.113;39821 B15552.84;38231 B15552.114;39391 B15552.87;39415 B15552.115;40611 B15552.88;44164 B15552.116;44260 B15552.91;44276 B15552.117;44588 B15552.92;31585 B15552.118;39421 B15552.95;39433 B15552.119;44290 B15552.96;34453 B15552.120;40616 B15552.99;40623 B15552.121;44596 B15552.100;45682 B15552.122;46247 B15552.103;46254 B15552.123;46321 B15552.104;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-252075) 67108864, degreeTerms% "13443 1;13446 -1;22883 -1;29066 -1;29080 -1;33916 -1;23954 -1;33926 -1;33931 -1;39821 -1;38231 -1;39391 -1;39415 -1;40611 -1;44164 -1;44260 -1;44276 -1;44588 -1;31585 -1;39421 -1;39433 -1;44290 -1;34453 -1;40616 -1;40623 -1;44596 -1;45682 -1;46247 -1;46254 -1;46321 -1;45770 -1;46329 -1;46331 -1;46361 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-9197) 1048576, degreeTerms% "13443 1;13445 -1;30772 -1;31568 -1;31581 -1;34448 -1;38231 -2;39391 -2;39415 -2;40611 -2;44164 -1;44260 -1;44276 -1;44588 -1;44294 -1;45655 -1;45670 -1;45757 -1;45682 -2;46247 -2;46254 -2;46321 -2;45770 -1;46329 -1;46331 -1;46361 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13445 B15552.126;30772 B15552.127;31568 B15552.85;31581 B15552.128;34448 B15552.86;38231 B15552.114;39391 B15552.87;39415 B15552.115;40611 B15552.88;38231 B15552.129;39391 B15552.89;39415 B15552.130;40611 B15552.90;44164 B15552.116;44260 B15552.91;44276 B15552.117;44588 B15552.92;44294 B15552.143;45655 B15552.101;45670 B15552.132;45757 B15552.102;45682 B15552.122;46247 B15552.103;46254 B15552.123;46321 B15552.104;45682 B15552.133;46247 B15552.105;46254 B15552.134;46321 B15552.106;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-71579) 33554432, degreeTerms% "13443 1;13444 -1;30748 -1;38182 -1;38215 -1;44172 -1;31585 -2;39421 -2;39433 -2;44290 -2;34453 -1;40616 -1;40623 -1;44596 -1;44294 -1;45655 -1;45670 -1;45757 -1;45682 -2;46247 -2;46254 -2;46321 -2;45770 -1;46329 -1;46331 -1;46361 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13444 B15552.126;30748 B15552.135;38182 B15552.93;38215 B15552.136;44172 B15552.94;31585 B15552.118;39421 B15552.95;39433 B15552.119;44290 B15552.96;31585 B15552.137;39421 B15552.97;39433 B15552.138;44290 B15552.98;34453 B15552.120;40616 B15552.99;40623 B15552.121;44596 B15552.100;44294 B15552.143;45655 B15552.101;45670 B15552.132;45757 B15552.102;45682 B15552.122;46247 B15552.103;46254 B15552.123;46321 B15552.104;45682 B15552.133;46247 B15552.105;46254 B15552.134;46321 B15552.106;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-847135) 33554432, degreeTerms% "13449 1;13453 -1;22864 -1;23948 -1;29071 -2;33917 -2;33928 -1;39822 -1;31570 -1;34449 -1;39394 -2;40612 -2;44262 -1;44589 -1;38186 -1;44174 -1;39424 -2;44291 -2;40618 -1;44597 -1;45657 -1;45758 -1;46249 -2;46322 -2;46330 -1;46362 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13453 B15552.76;22864 B15552.77;23948 B15552.78;29071 B15552.79;33917 B15552.80;29071 B15552.81;33917 B15552.82;33928 B15552.83;39822 B15552.84;31570 B15552.85;34449 B15552.86;39394 B15552.87;40612 B15552.88;39394 B15552.89;40612 B15552.90;44262 B15552.91;44589 B15552.92;38186 B15552.93;44174 B15552.94;39424 B15552.95;44291 B15552.96;39424 B15552.97;44291 B15552.98;40618 B15552.99;44597 B15552.100;45657 B15552.101;45758 B15552.102;46249 B15552.103;46322 B15552.104;46249 B15552.105;46322 B15552.106;46330 B15552.107;46362 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-847135) 33554432, degreeTerms% "13449 1;13453 -1;22864 -1;23948 -1;29071 -2;33917 -2;33928 -1;39822 -1;31570 -1;34449 -1;39394 -2;40612 -2;44262 -1;44589 -1;38186 -1;44174 -1;39424 -2;44291 -2;40618 -1;44597 -1;45657 -1;45758 -1;46249 -2;46322 -2;46330 -1;46362 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-17227) 2097152, degreeTerms% "13449 1;13452 -1;22884 -1;29071 -2;33917 -1;23955 -1;33928 -2;39822 -1;38232 -1;39394 -2;40612 -1;44165 -1;44262 -2;44589 -1;31586 -1;39424 -2;44291 -1;34454 -1;40618 -2;44597 -1;45683 -1;46249 -2;46322 -1;45771 -1;46330 -2;46362 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13452 B15552.109;22884 B15552.110;29071 B15552.79;29071 B15552.111;33917 B15552.80;23955 B15552.112;33928 B15552.83;33928 B15552.113;39822 B15552.84;38232 B15552.114;39394 B15552.87;39394 B15552.115;40612 B15552.88;44165 B15552.116;44262 B15552.91;44262 B15552.117;44589 B15552.92;31586 B15552.118;39424 B15552.95;39424 B15552.119;44291 B15552.96;34454 B15552.120;40618 B15552.99;40618 B15552.121;44597 B15552.100;45683 B15552.122;46249 B15552.103;46249 B15552.123;46322 B15552.104;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-17227) 2097152, degreeTerms% "13449 1;13452 -1;22884 -1;29071 -2;33917 -1;23955 -1;33928 -2;39822 -1;38232 -1;39394 -2;40612 -1;44165 -1;44262 -2;44589 -1;31586 -1;39424 -2;44291 -1;34454 -1;40618 -2;44597 -1;45683 -1;46249 -2;46322 -1;45771 -1;46330 -2;46362 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-710479) 16777216, degreeTerms% "13449 1;13451 -1;30773 -1;31570 -2;34449 -1;38232 -2;39394 -4;40612 -2;44165 -1;44262 -2;44589 -1;44295 -1;45657 -2;45758 -1;45683 -2;46249 -4;46322 -2;45771 -1;46330 -2;46362 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13451 B15552.126;30773 B15552.127;31570 B15552.85;31570 B15552.128;34449 B15552.86;38232 B15552.114;39394 B15552.87;39394 B15552.115;40612 B15552.88;38232 B15552.129;39394 B15552.89;39394 B15552.130;40612 B15552.90;44165 B15552.116;44262 B15552.91;44262 B15552.117;44589 B15552.92;44295 B15552.143;45657 B15552.101;45657 B15552.132;45758 B15552.102;45683 B15552.122;46249 B15552.103;46249 B15552.123;46322 B15552.104;45683 B15552.133;46249 B15552.105;46249 B15552.134;46322 B15552.106;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1445089) 67108864, degreeTerms% "13449 1;13450 -1;30749 -1;38186 -2;44174 -1;31586 -2;39424 -4;44291 -2;34454 -1;40618 -2;44597 -1;44295 -1;45657 -2;45758 -1;45683 -2;46249 -4;46322 -2;45771 -1;46330 -2;46362 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13450 B15552.126;30749 B15552.135;38186 B15552.93;38186 B15552.136;44174 B15552.94;31586 B15552.118;39424 B15552.95;39424 B15552.119;44291 B15552.96;31586 B15552.137;39424 B15552.97;39424 B15552.138;44291 B15552.98;34454 B15552.120;40618 B15552.99;40618 B15552.121;44597 B15552.100;44295 B15552.143;45657 B15552.101;45657 B15552.132;45758 B15552.102;45683 B15552.122;46249 B15552.103;46249 B15552.123;46322 B15552.104;45683 B15552.133;46249 B15552.105;46249 B15552.134;46322 B15552.106;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-164965) 16777216, degreeTerms% "13454 1;13457 -1;22866 -1;23951 -1;29068 -1;33919 -2;29072 -1;33921 -1;39823 -1;31571 -1;34450 -1;39395 -2;40613 -2;39398 -1;40615 -1;44265 -2;44591 -2;38190 -1;44167 -1;39416 -1;44279 -1;45660 -1;45761 -1;46250 -1;46324 -2;46251 -1;46325 -1;46363 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13457 B15552.145;22866 B15552.77;23951 B15552.78;29068 B15552.79;33919 B15552.80;29072 B15552.81;33921 B15552.82;33919 B15552.83;39823 B15552.84;31571 B15552.85;34450 B15552.86;39395 B15552.87;40613 B15552.88;39398 B15552.89;40615 B15552.90;44265 B15552.91;44591 B15552.92;38190 B15552.93;44167 B15552.94;39395 B15552.95;44265 B15552.96;39416 B15552.97;44279 B15552.98;40613 B15552.99;44591 B15552.100;45660 B15552.101;45761 B15552.102;46250 B15552.103;46324 B15552.104;46251 B15552.105;46325 B15552.106;46324 B15552.107;46363 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-815699) 67108864, degreeTerms% "13454 1;13456 -1;22880 -1;23951 -1;29072 -1;33919 -1;29081 -1;33921 -2;39823 -1;31582 -1;34450 -1;39416 -1;40613 -1;39419 -2;40615 -2;44279 -2;44591 -2;38219 -1;44167 -1;39398 -1;44265 -1;45673 -1;45761 -1;46251 -1;46324 -1;46255 -1;46325 -2;46363 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13456 B15552.145;22880 B15552.139;23951 B15552.78;29072 B15552.146;33919 B15552.80;29081 B15552.140;33921 B15552.82;33921 B15552.113;39823 B15552.84;31582 B15552.128;34450 B15552.86;39416 B15552.115;40613 B15552.88;39419 B15552.130;40615 B15552.90;44279 B15552.117;44591 B15552.92;38219 B15552.136;44167 B15552.94;39398 B15552.119;44265 B15552.96;39419 B15552.138;44279 B15552.98;40615 B15552.121;44591 B15552.100;45673 B15552.132;45761 B15552.102;46251 B15552.147;46324 B15552.104;46255 B15552.134;46325 B15552.106;46325 B15552.125;46363 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-164965) 16777216, degreeTerms% "13454 1;13457 -1;22866 -1;29068 -1;29072 -1;33919 -2;23951 -1;33921 -1;39823 -1;38190 -1;39395 -2;39416 -1;40613 -2;44167 -1;44265 -2;44279 -1;44591 -2;31571 -1;39398 -1;34450 -1;40615 -1;45660 -1;46250 -1;46251 -1;46324 -2;45761 -1;46325 -1;46363 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13457 B15552.145;22866 B15552.77;23951 B15552.78;29068 B15552.79;33919 B15552.80;29072 B15552.81;33921 B15552.82;33919 B15552.83;39823 B15552.84;31571 B15552.85;34450 B15552.86;39395 B15552.87;40613 B15552.88;39398 B15552.89;40615 B15552.90;44265 B15552.91;44591 B15552.92;38190 B15552.93;44167 B15552.94;39395 B15552.95;44265 B15552.96;39416 B15552.97;44279 B15552.98;40613 B15552.99;44591 B15552.100;45660 B15552.101;45761 B15552.102;46250 B15552.103;46324 B15552.104;46251 B15552.105;46325 B15552.106;46324 B15552.107;46363 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-815699) 67108864, degreeTerms% "13454 1;13456 -1;22880 -1;29072 -1;29081 -1;33921 -2;23951 -1;33919 -1;39823 -1;38219 -1;39398 -1;39419 -2;40615 -2;44167 -1;44265 -1;44279 -2;44591 -2;31582 -1;39416 -1;34450 -1;40613 -1;45673 -1;46251 -1;46255 -1;46325 -2;45761 -1;46324 -1;46363 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13456 B15552.145;22880 B15552.139;23951 B15552.78;29072 B15552.146;33919 B15552.80;29081 B15552.140;33921 B15552.82;33921 B15552.113;39823 B15552.84;31582 B15552.128;34450 B15552.86;39416 B15552.115;40613 B15552.88;39419 B15552.130;40615 B15552.90;44279 B15552.117;44591 B15552.92;38219 B15552.136;44167 B15552.94;39398 B15552.119;44265 B15552.96;39419 B15552.138;44279 B15552.98;40615 B15552.121;44591 B15552.100;45673 B15552.132;45761 B15552.102;46251 B15552.147;46324 B15552.104;46255 B15552.134;46325 B15552.106;46325 B15552.125;46363 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-49597) 4194304, degreeTerms% "13454 1;13455 -1;30754 -1;31571 -1;31582 -1;34450 -1;38190 -1;39395 -1;39416 -1;40613 -1;38219 -1;39398 -1;39419 -1;40615 -1;44167 -1;44265 -1;44279 -1;44591 -1;44297 -1;45660 -2;45673 -2;45761 -2;46250 -1;46251 -2;46324 -2;46255 -1;46325 -2;46363 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13455 B15552.145;30754 B15552.127;31571 B15552.85;31582 B15552.128;34450 B15552.86;38190 B15552.114;39395 B15552.87;39416 B15552.115;40613 B15552.88;38219 B15552.129;39398 B15552.89;39419 B15552.130;40615 B15552.90;44167 B15552.116;44265 B15552.91;44279 B15552.117;44591 B15552.92;44297 B15552.131;45660 B15552.101;45673 B15552.132;45761 B15552.102;45660 B15552.122;46250 B15552.103;46251 B15552.147;46324 B15552.104;45673 B15552.133;46251 B15552.105;46255 B15552.134;46325 B15552.106;45761 B15552.124;46324 B15552.107;46325 B15552.125;46363 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-49597) 4194304, degreeTerms% "13454 1;13455 -1;30754 -1;38190 -1;38219 -1;44167 -1;31571 -1;39395 -1;39398 -1;44265 -1;31582 -1;39416 -1;39419 -1;44279 -1;34450 -1;40613 -1;40615 -1;44591 -1;44297 -1;45660 -2;45673 -2;45761 -2;46250 -1;46251 -2;46324 -2;46255 -1;46325 -2;46363 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13455 B15552.145;30754 B15552.127;31571 B15552.85;31582 B15552.128;34450 B15552.86;38190 B15552.114;39395 B15552.87;39416 B15552.115;40613 B15552.88;38219 B15552.129;39398 B15552.89;39419 B15552.130;40615 B15552.90;44167 B15552.116;44265 B15552.91;44279 B15552.117;44591 B15552.92;44297 B15552.131;45660 B15552.101;45673 B15552.132;45761 B15552.102;45660 B15552.122;46250 B15552.103;46251 B15552.147;46324 B15552.104;45673 B15552.133;46251 B15552.105;46255 B15552.134;46325 B15552.106;45761 B15552.124;46324 B15552.107;46325 B15552.125;46363 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-66559) 16777216, degreeTerms% "13458 1;13464 -1;22955 -1;23956 -1;29137 -1;33932 -1;29347 -1;34026 -1;35909 -1;40004 -1;31418 -1;34076 -1;38954 -1;40050 -1;39448 -1;40634 -1;44339 -1;44598 -1;38298 -1;44905 -1;40992 -1;45309 -1;41228 -1;45407 -1;42145 -1;46199 -1;45167 -1;45444 -1;45644 -1;46240 -1;46372 -1;46426 -1;46472 -1;46549 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13464 B15552.163;22955 B15552.164;23956 B15552.165;29137 B15552.166;33932 B15552.167;29347 B15552.168;34026 B15552.169;35909 B15552.170;40004 B15552.171;31418 B15552.172;34076 B15552.173;38954 B15552.174;40050 B15552.175;39448 B15552.176;40634 B15552.177;44339 B15552.178;44598 B15552.179;38298 B15552.180;44905 B15552.181;40992 B15552.182;45309 B15552.183;41228 B15552.184;45407 B15552.185;42145 B15552.186;46199 B15552.187;45167 B15552.188;45444 B15552.189;45644 B15552.190;46240 B15552.191;46372 B15552.192;46426 B15552.193;46472 B15552.194;46549 B15552.195"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-12405) 1048576, degreeTerms% "13458 1;13463 -1;22989 -1;23956 -1;29175 -1;33932 -1;31463 -1;34026 -1;38996 -1;40004 -1;29407 -1;34076 -1;35942 -1;40050 -1;39486 -1;40634 -1;44369 -1;44598 -1;38343 -1;44905 -1;41015 -1;45309 -1;45150 -1;45407 -1;45635 -1;46199 -1;41254 -1;45444 -1;42168 -1;46240 -1;46388 -1;46426 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13463 B15552.163;22989 B15552.196;23956 B15552.165;29175 B15552.197;33932 B15552.167;31463 B15552.198;34026 B15552.169;38996 B15552.199;40004 B15552.171;29407 B15552.200;34076 B15552.173;35942 B15552.201;40050 B15552.175;39486 B15552.202;40634 B15552.177;44369 B15552.203;44598 B15552.179;38343 B15552.204;44905 B15552.181;41015 B15552.205;45309 B15552.183;45150 B15552.206;45407 B15552.185;45635 B15552.207;46199 B15552.187;41254 B15552.208;45444 B15552.189;42168 B15552.209;46240 B15552.191;46388 B15552.210;46426 B15552.193;46492 B15552.211;46549 B15552.195"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1835283) 67108864, degreeTerms% "13458 1;13462 -1;25695 -1;29137 -1;29175 -1;33932 -1;29765 -1;35909 -1;38996 -1;40004 -1;29775 -1;38954 -1;35942 -1;40050 -1;40923 -1;44339 -1;44369 -1;44598 -1;29831 -1;40992 -1;41015 -1;45309 -1;36174 -1;42145 -1;45635 -1;46199 -1;36189 -1;45644 -1;42168 -1;46240 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13462 B15552.163;25695 B15552.212;29137 B15552.166;29175 B15552.197;33932 B15552.167;29765 B15552.213;35909 B15552.170;38996 B15552.199;40004 B15552.171;29775 B15552.214;38954 B15552.174;35942 B15552.201;40050 B15552.175;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B15552.179;29831 B15552.216;40992 B15552.182;41015 B15552.205;45309 B15552.183;36174 B15552.217;42145 B15552.186;45635 B15552.207;46199 B15552.187;36189 B15552.218;45644 B15552.190;42168 B15552.209;46240 B15552.191;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1569037) 67108864, degreeTerms% "13458 1;13461 -1;26195 -1;29347 -1;31463 -1;34026 -1;29765 -1;35909 -1;38996 -1;40004 -1;37085 -1;39448 -1;39486 -1;40634 -1;40923 -1;44339 -1;44369 -1;44598 -1;33430 -1;41228 -1;45150 -1;45407 -1;36174 -1;42145 -1;45635 -1;46199 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13461 B15552.163;26195 B15552.220;29347 B15552.168;31463 B15552.198;34026 B15552.169;29765 B15552.213;35909 B15552.170;38996 B15552.199;40004 B15552.171;37085 B15552.221;39448 B15552.176;39486 B15552.202;40634 B15552.177;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B15552.179;33430 B15552.222;41228 B15552.184;45150 B15552.206;45407 B15552.185;36174 B15552.217;42145 B15552.186;45635 B15552.207;46199 B15552.187;41919 B15552.223;46372 B15552.192;46388 B15552.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-313905) 16777216, degreeTerms% "13458 1;13460 -1;26210 -1;31418 -1;29407 -1;34076 -1;29775 -1;38954 -1;35942 -1;40050 -1;37085 -1;39448 -1;39486 -1;40634 -1;40923 -1;44339 -1;44369 -1;44598 -1;33437 -1;45167 -1;41254 -1;45444 -1;36189 -1;45644 -1;42168 -1;46240 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13460 B15552.163;26210 B15552.224;31418 B15552.172;29407 B15552.200;34076 B15552.173;29775 B15552.214;38954 B15552.174;35942 B15552.201;40050 B15552.175;37085 B15552.221;39448 B15552.176;39486 B15552.202;40634 B15552.177;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B15552.179;33437 B15552.225;45167 B15552.188;41254 B15552.208;45444 B15552.189;36189 B15552.218;45644 B15552.190;42168 B15552.209;46240 B15552.191;41919 B15552.223;46372 B15552.192;46388 B15552.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-71011) 4194304, degreeTerms% "13458 1;13459 -1;27005 -1;38298 -1;38343 -1;44905 -1;29831 -1;40992 -1;41015 -1;45309 -1;33430 -1;41228 -1;45150 -1;45407 -1;36174 -1;42145 -1;45635 -1;46199 -1;33437 -1;45167 -1;41254 -1;45444 -1;36189 -1;45644 -1;42168 -1;46240 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13459 B15552.163;27005 B15552.226;38298 B15552.180;38343 B15552.204;44905 B15552.181;29831 B15552.216;40992 B15552.182;41015 B15552.205;45309 B15552.183;33430 B15552.222;41228 B15552.184;45150 B15552.206;45407 B15552.185;36174 B15552.217;42145 B15552.186;45635 B15552.207;46199 B15552.187;33437 B15552.225;45167 B15552.188;41254 B15552.208;45444 B15552.189;36189 B15552.218;45644 B15552.190;42168 B15552.209;46240 B15552.191;41919 B15552.223;46372 B15552.192;46388 B15552.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (222957) 33554432, degreeTerms% "13465 1;13471 -1;22956 -1;23957 -1;29138 -1;33933 -1;29348 -1;34027 -1;35911 -1;40006 -1;31408 -1;34069 -1;38955 -1;40051 -1;39437 -1;40626 -1;44340 -1;44600 -1;38299 -1;44906 -1;40998 -1;45310 -1;41231 -1;45410 -1;42154 -1;46202 -1;45135 -1;45441 -1;45647 -1;46243 -1;46373 -1;46427 -1;46482 -1;46550 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13471 B15552.163;22956 B15552.164;23957 B15552.165;29138 B15552.166;33933 B15552.167;29348 B15552.168;34027 B15552.169;35911 B15552.170;40006 B15552.171;31408 B15552.172;34069 B15552.173;38955 B15552.174;40051 B15552.175;39437 B15552.176;40626 B15552.177;44340 B15552.178;44600 B15552.179;38299 B15552.180;44906 B15552.181;40998 B15552.182;45310 B15552.183;41231 B15552.184;45410 B15552.185;42154 B15552.186;46202 B15552.187;45135 B15552.227;45441 B15552.189;45647 B15552.190;46243 B15552.191;46373 B15552.228;46427 B15552.193;46482 B15552.194;46550 B15552.195"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-260009) 8388608, degreeTerms% "13465 1;13470 -1;22990 -1;23957 -1;29179 -1;33933 -1;31464 -1;34027 -1;38997 -1;40006 -1;29389 -1;34069 -1;35944 -1;40051 -1;39479 -1;40626 -1;44370 -1;44600 -1;38345 -1;44906 -1;41023 -1;45310 -1;45152 -1;45410 -1;45641 -1;46202 -1;41205 -1;45441 -1;42171 -1;46243 -1;46389 -1;46427 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13470 B15552.163;22990 B15552.196;23957 B15552.165;29179 B15552.197;33933 B15552.167;31464 B15552.198;34027 B15552.169;38997 B15552.199;40006 B15552.171;29389 B15552.200;34069 B15552.173;35944 B15552.201;40051 B15552.175;39479 B15552.202;40626 B15552.177;44370 B15552.203;44600 B15552.179;38345 B15552.204;44906 B15552.181;41023 B15552.205;45310 B15552.183;45152 B15552.206;45410 B15552.185;45641 B15552.207;46202 B15552.187;41205 B15552.208;45441 B15552.189;42171 B15552.209;46243 B15552.191;46389 B15552.229;46427 B15552.193;46494 B15552.211;46550 B15552.195"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2864849) 33554432, degreeTerms% "13465 1;13469 -1;25700 -1;29138 -1;29179 -1;33933 -1;29773 -1;35911 -1;38997 -1;40006 -1;29778 -1;38955 -1;35944 -1;40051 -1;40929 -1;44340 -1;44370 -1;44600 -1;29839 -1;40998 -1;41023 -1;45310 -1;36181 -1;42154 -1;45641 -1;46202 -1;36192 -1;45647 -1;42171 -1;46243 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13469 B15552.163;25700 B15552.212;29138 B15552.166;29179 B15552.197;33933 B15552.167;29773 B15552.213;35911 B15552.170;38997 B15552.199;40006 B15552.171;29778 B15552.214;38955 B15552.174;35944 B15552.201;40051 B15552.175;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B15552.179;29839 B15552.216;40998 B15552.182;41023 B15552.205;45310 B15552.183;36181 B15552.217;42154 B15552.186;45641 B15552.207;46202 B15552.187;36192 B15552.218;45647 B15552.190;42171 B15552.209;46243 B15552.191;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2124633) 67108864, degreeTerms% "13465 1;13468 -1;26197 -1;29348 -1;31464 -1;34027 -1;29773 -1;35911 -1;38997 -1;40006 -1;37069 -1;39437 -1;39479 -1;40626 -1;40929 -1;44340 -1;44370 -1;44600 -1;33433 -1;41231 -1;45152 -1;45410 -1;36181 -1;42154 -1;45641 -1;46202 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13468 B15552.163;26197 B15552.220;29348 B15552.168;31464 B15552.198;34027 B15552.169;29773 B15552.213;35911 B15552.170;38997 B15552.199;40006 B15552.171;37069 B15552.230;39437 B15552.176;39479 B15552.202;40626 B15552.177;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B15552.179;33433 B15552.222;41231 B15552.184;45152 B15552.206;45410 B15552.185;36181 B15552.217;42154 B15552.186;45641 B15552.207;46202 B15552.187;41923 B15552.223;46373 B15552.228;46389 B15552.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1351567) 67108864, degreeTerms% "13465 1;13467 -1;26177 -1;31408 -1;29389 -1;34069 -1;29778 -1;38955 -1;35944 -1;40051 -1;37069 -1;39437 -1;39479 -1;40626 -1;40929 -1;44340 -1;44370 -1;44600 -1;33402 -1;45135 -1;41205 -1;45441 -1;36192 -1;45647 -1;42171 -1;46243 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13467 B15552.163;26177 B15552.224;31408 B15552.172;29389 B15552.200;34069 B15552.173;29778 B15552.214;38955 B15552.174;35944 B15552.201;40051 B15552.175;37069 B15552.230;39437 B15552.176;39479 B15552.202;40626 B15552.177;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B15552.179;33402 B15552.225;45135 B15552.227;41205 B15552.208;45441 B15552.189;36192 B15552.218;45647 B15552.190;42171 B15552.209;46243 B15552.191;41923 B15552.223;46373 B15552.228;46389 B15552.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-253779) 8388608, degreeTerms% "13465 1;13466 -1;27009 -1;38299 -1;38345 -1;44906 -1;29839 -1;40998 -1;41023 -1;45310 -1;33433 -1;41231 -1;45152 -1;45410 -1;36181 -1;42154 -1;45641 -1;46202 -1;33402 -1;45135 -1;41205 -1;45441 -1;36192 -1;45647 -1;42171 -1;46243 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13466 B15552.163;27009 B15552.226;38299 B15552.180;38345 B15552.204;44906 B15552.181;29839 B15552.216;40998 B15552.182;41023 B15552.205;45310 B15552.183;33433 B15552.222;41231 B15552.184;45152 B15552.206;45410 B15552.185;36181 B15552.217;42154 B15552.186;45641 B15552.207;46202 B15552.187;33402 B15552.225;45135 B15552.227;41205 B15552.208;45441 B15552.189;36192 B15552.218;45647 B15552.190;42171 B15552.209;46243 B15552.191;41923 B15552.223;46373 B15552.228;46389 B15552.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (88303) 16777216, degreeTerms% "13472 1;13478 -1;22957 -1;23958 -1;29139 -1;33935 -1;29349 -1;34029 -1;35910 -1;40007 -1;31419 -1;34078 -1;38957 -1;40053 -1;39450 -1;40636 -1;44341 -1;44601 -1;38288 -1;44894 -1;40997 -1;45311 -1;41229 -1;45409 -1;42152 -1;46201 -1;45153 -1;45445 -1;45652 -1;46246 -1;46374 -1;46428 -1;46479 -1;46551 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13478 B15552.163;22957 B15552.164;23958 B15552.165;29139 B15552.166;33935 B15552.167;29349 B15552.168;34029 B15552.169;35910 B15552.170;40007 B15552.171;31419 B15552.172;34078 B15552.173;38957 B15552.174;40053 B15552.175;39450 B15552.176;40636 B15552.177;44341 B15552.178;44601 B15552.179;38288 B15552.180;44894 B15552.181;40997 B15552.182;45311 B15552.183;41229 B15552.184;45409 B15552.185;42152 B15552.186;46201 B15552.187;45153 B15552.227;45445 B15552.189;45652 B15552.190;46246 B15552.191;46374 B15552.228;46428 B15552.193;46479 B15552.194;46551 B15552.195"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1251879) 67108864, degreeTerms% "13472 1;13477 -1;22991 -1;23958 -1;29180 -1;33935 -1;31465 -1;34029 -1;38998 -1;40007 -1;29408 -1;34078 -1;35946 -1;40053 -1;39487 -1;40636 -1;44371 -1;44601 -1;38328 -1;44894 -1;41021 -1;45311 -1;45151 -1;45409 -1;45640 -1;46201 -1;41256 -1;45445 -1;42177 -1;46246 -1;46392 -1;46428 -1;46497 -1;46551 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13477 B15552.163;22991 B15552.196;23958 B15552.165;29180 B15552.197;33935 B15552.167;31465 B15552.198;34029 B15552.169;38998 B15552.199;40007 B15552.171;29408 B15552.200;34078 B15552.173;35946 B15552.201;40053 B15552.175;39487 B15552.202;40636 B15552.177;44371 B15552.203;44601 B15552.179;38328 B15552.204;44894 B15552.181;41021 B15552.205;45311 B15552.183;45151 B15552.206;45409 B15552.185;45640 B15552.207;46201 B15552.187;41256 B15552.208;45445 B15552.189;42177 B15552.209;46246 B15552.191;46392 B15552.210;46428 B15552.193;46497 B15552.211;46551 B15552.195"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15728
end
