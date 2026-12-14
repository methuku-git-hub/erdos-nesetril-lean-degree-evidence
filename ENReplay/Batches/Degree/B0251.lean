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
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15936
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P025
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1346815) 67108864, degreeTerms% "13821 1;13823 -1;26860 -1;31507 -1;29554 -1;34189 -1;33284 -1;39120 -1;36090 -1;40199 -1;38722 -1;39590 -2;40687 -1;44225 -1;44468 -2;44678 -1;39459 -1;45329 -1;41713 -1;45558 -1;42202 -1;46254 -1;43014 -1;46331 -1;46364 -1;46447 -2;46598 -1;46659 -1;46779 -2;46855 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13823 B15936.33;26860 B15936.34;29554 B15936.35;31507 B15936.67;34189 B15936.37;33284 B15936.5;36090 B15936.6;39120 B15936.7;40199 B15936.8;38722 B15936.78;39590 B15936.39;39590 B15936.40;40687 B15936.41;44225 B15936.13;44468 B15936.14;44468 B15936.15;44678 B15936.16;39459 B15936.42;41713 B15936.43;45329 B15936.83;45558 B15936.45;42202 B15936.21;43014 B15936.22;46254 B15936.23;46331 B15936.24;46364 B15936.79;46447 B15936.80;46447 B15936.69;46598 B15936.81;46659 B15936.29;46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13821 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (16691) 16777216, degreeTerms% "13821 1;13822 -1;36816 -1;38609 -2;44965 -1;37439 -1;41635 -2;45406 -1;39459 -2;41713 -2;45329 -2;45558 -2;42202 -2;43014 -2;46254 -2;46331 -2;46364 -1;46447 -2;46598 -1;46659 -1;46779 -2;46855 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13822 B15936.0;36816 B15936.50;38609 B15936.51;38609 B15936.52;44965 B15936.53;37439 B15936.17;41635 B15936.63;41635 B15936.74;45406 B15936.20;39459 B15936.42;41713 B15936.43;45329 B15936.83;45558 B15936.45;42202 B15936.21;43014 B15936.22;46254 B15936.23;46331 B15936.24;39459 B15936.54;45329 B15936.77;41713 B15936.56;45558 B15936.57;42202 B15936.25;46254 B15936.26;43014 B15936.27;46331 B15936.28;46364 B15936.79;46447 B15936.80;46447 B15936.69;46598 B15936.81;46659 B15936.29;46779 B15936.30;46779 B15936.31;46855 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1021143) 67108864, degreeTerms% "13826 1;13832 -1;23076 -1;24016 -1;29413 -1;34195 -1;29425 -1;34208 -1;35960 -1;40200 -1;31550 -1;34470 -1;39605 -1;40693 -1;39630 -1;40712 -1;44472 -1;44679 -1;38404 -1;44976 -1;41264 -1;45456 -1;41319 -1;45470 -1;42399 -1;46256 -1;45644 -1;45905 -1;46465 -1;46675 -1;46472 -1;46689 -1;46864 -1;47014 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13832 B15936.89;23076 B15936.90;24016 B15936.91;29413 B15936.92;34195 B15936.93;29425 B15936.94;34208 B15936.95;35960 B15936.96;40200 B15936.97;31550 B15936.98;34470 B15936.99;39605 B15936.100;40693 B15936.101;39630 B15936.102;40712 B15936.103;44472 B15936.104;44679 B15936.105;38404 B15936.106;44976 B15936.107;41264 B15936.108;45456 B15936.109;41319 B15936.110;45470 B15936.111;42399 B15936.112;46256 B15936.113;45644 B15936.114;45905 B15936.115;46465 B15936.116;46675 B15936.117;46472 B15936.118;46689 B15936.119;46864 B15936.120;47014 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-976157) 67108864, degreeTerms% "13826 1;13831 -1;23352 -1;24016 -1;31811 -1;34195 -1;31837 -1;34208 -1;39824 -1;40200 -1;31918 -1;34470 -1;40050 -1;40693 -1;40067 -1;40712 -1;44598 -1;44679 -1;43959 -1;44976 -1;45171 -1;45456 -1;45226 -1;45470 -1;45736 -1;46256 -1;45781 -1;45905 -1;46600 -1;46675 -1;46609 -1;46689 -1;46926 -1;47014 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13831 B15936.89;23352 B15936.122;24016 B15936.91;31811 B15936.123;34195 B15936.93;31837 B15936.124;34208 B15936.95;39824 B15936.125;40200 B15936.97;31918 B15936.126;34470 B15936.99;40050 B15936.127;40693 B15936.101;40067 B15936.128;40712 B15936.103;44598 B15936.129;44679 B15936.105;43959 B15936.130;44976 B15936.107;45171 B15936.131;45456 B15936.109;45226 B15936.132;45470 B15936.111;45736 B15936.133;46256 B15936.113;45781 B15936.134;45905 B15936.115;46600 B15936.135;46675 B15936.117;46609 B15936.136;46689 B15936.119;46926 B15936.137;47014 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-864161) 33554432, degreeTerms% "13826 1;13830 -1;26216 -1;29413 -1;31811 -1;34195 -1;29950 -1;35960 -1;39824 -1;40200 -1;37139 -1;39605 -1;40050 -1;40693 -1;41512 -1;44472 -1;44598 -1;44679 -1;33674 -1;41264 -1;45171 -1;45456 -1;36423 -1;42399 -1;45736 -1;46256 -1;42236 -1;46465 -1;46600 -1;46675 -1;43103 -1;46864 -1;46926 -1;47014 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13830 B15936.89;26216 B15936.138;29413 B15936.92;31811 B15936.123;34195 B15936.93;29950 B15936.139;35960 B15936.96;39824 B15936.125;40200 B15936.97;37139 B15936.140;39605 B15936.100;40050 B15936.127;40693 B15936.101;41512 B15936.141;44472 B15936.104;44598 B15936.129;44679 B15936.105;33674 B15936.142;41264 B15936.108;45171 B15936.131;45456 B15936.109;36423 B15936.143;42399 B15936.112;45736 B15936.133;46256 B15936.113;42236 B15936.144;46465 B15936.116;46600 B15936.135;46675 B15936.117;43103 B15936.145;46864 B15936.120;46926 B15936.137;47014 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-582017) 33554432, degreeTerms% "13826 1;13829 -1;26261 -1;29425 -1;31837 -1;34208 -1;29950 -1;35960 -1;39824 -1;40200 -1;37195 -1;39630 -1;40067 -1;40712 -1;41512 -1;44472 -1;44598 -1;44679 -1;33730 -1;41319 -1;45226 -1;45470 -1;36423 -1;42399 -1;45736 -1;46256 -1;42268 -1;46472 -1;46609 -1;46689 -1;43103 -1;46864 -1;46926 -1;47014 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13829 B15936.89;26261 B15936.146;29425 B15936.94;31837 B15936.124;34208 B15936.95;29950 B15936.139;35960 B15936.96;39824 B15936.125;40200 B15936.97;37195 B15936.147;39630 B15936.102;40067 B15936.128;40712 B15936.103;41512 B15936.141;44472 B15936.104;44598 B15936.129;44679 B15936.105;33730 B15936.148;41319 B15936.110;45226 B15936.132;45470 B15936.111;36423 B15936.143;42399 B15936.112;45736 B15936.133;46256 B15936.113;42268 B15936.149;46472 B15936.118;46609 B15936.136;46689 B15936.119;43103 B15936.145;46864 B15936.120;46926 B15936.137;47014 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-470523) 33554432, degreeTerms% "13826 1;13828 -1;30348 -1;31550 -1;31918 -1;34470 -1;37139 -1;39605 -1;40050 -1;40693 -1;37195 -1;39630 -1;40067 -1;40712 -1;41512 -1;44472 -1;44598 -1;44679 -1;39937 -1;45644 -1;45781 -1;45905 -1;42236 -1;46465 -1;46600 -1;46675 -1;42268 -1;46472 -1;46609 -1;46689 -1;43103 -1;46864 -1;46926 -1;47014 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13828 B15936.89;30348 B15936.150;31550 B15936.98;31918 B15936.126;34470 B15936.99;37139 B15936.140;39605 B15936.100;40050 B15936.127;40693 B15936.101;37195 B15936.147;39630 B15936.102;40067 B15936.128;40712 B15936.103;41512 B15936.141;44472 B15936.104;44598 B15936.129;44679 B15936.105;39937 B15936.151;45644 B15936.114;45781 B15936.134;45905 B15936.115;42236 B15936.144;46465 B15936.116;46600 B15936.135;46675 B15936.117;42268 B15936.149;46472 B15936.118;46609 B15936.136;46689 B15936.119;43103 B15936.145;46864 B15936.120;46926 B15936.137;47014 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13826 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-722027) 33554432, degreeTerms% "13826 1;13827 -1;31001 -1;38404 -1;43959 -1;44976 -1;33674 -1;41264 -1;45171 -1;45456 -1;33730 -1;41319 -1;45226 -1;45470 -1;36423 -1;42399 -1;45736 -1;46256 -1;39937 -1;45644 -1;45781 -1;45905 -1;42236 -1;46465 -1;46600 -1;46675 -1;42268 -1;46472 -1;46609 -1;46689 -1;43103 -1;46864 -1;46926 -1;47014 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13827 B15936.89;31001 B15936.152;38404 B15936.106;43959 B15936.130;44976 B15936.107;33674 B15936.142;41264 B15936.108;45171 B15936.131;45456 B15936.109;33730 B15936.148;41319 B15936.110;45226 B15936.132;45470 B15936.111;36423 B15936.143;42399 B15936.112;45736 B15936.133;46256 B15936.113;39937 B15936.151;45644 B15936.114;45781 B15936.134;45905 B15936.115;42236 B15936.144;46465 B15936.116;46600 B15936.135;46675 B15936.117;42268 B15936.149;46472 B15936.118;46609 B15936.136;46689 B15936.119;43103 B15936.145;46864 B15936.120;46926 B15936.137;47014 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2501513) 67108864, degreeTerms% "13833 1;13838 -1;23077 -1;24017 -1;29414 -2;34196 -2;35961 -1;40201 -1;31551 -1;34471 -1;39607 -2;40695 -2;44473 -1;44680 -1;38405 -1;44977 -1;41269 -2;45457 -2;42403 -1;46257 -1;45645 -1;45906 -1;46466 -2;46676 -2;46865 -1;47015 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13838 B15936.89;23077 B15936.90;24017 B15936.91;29414 B15936.92;34196 B15936.93;29414 B15936.94;34196 B15936.95;35961 B15936.96;40201 B15936.97;31551 B15936.98;34471 B15936.99;39607 B15936.100;40695 B15936.101;39607 B15936.102;40695 B15936.103;44473 B15936.104;44680 B15936.105;38405 B15936.106;44977 B15936.107;41269 B15936.108;45457 B15936.109;41269 B15936.110;45457 B15936.111;42403 B15936.112;46257 B15936.113;45645 B15936.114;45906 B15936.115;46466 B15936.153;46676 B15936.117;46466 B15936.118;46676 B15936.119;46865 B15936.154;47015 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2596977) 67108864, degreeTerms% "13833 1;13837 -1;23353 -1;24017 -1;31815 -2;34196 -2;39825 -1;40201 -1;31919 -1;34471 -1;40052 -2;40695 -2;44599 -1;44680 -1;43960 -1;44977 -1;45176 -2;45457 -2;45739 -1;46257 -1;45782 -1;45906 -1;46601 -2;46676 -2;46927 -1;47015 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13837 B15936.89;23353 B15936.122;24017 B15936.91;31815 B15936.123;34196 B15936.93;31815 B15936.124;34196 B15936.95;39825 B15936.125;40201 B15936.97;31919 B15936.126;34471 B15936.99;40052 B15936.127;40695 B15936.101;40052 B15936.128;40695 B15936.103;44599 B15936.129;44680 B15936.105;43960 B15936.130;44977 B15936.107;45176 B15936.131;45457 B15936.109;45176 B15936.132;45457 B15936.111;45739 B15936.133;46257 B15936.113;45782 B15936.134;45906 B15936.115;46601 B15936.155;46676 B15936.117;46601 B15936.136;46676 B15936.119;46927 B15936.137;47015 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-361351) 16777216, degreeTerms% "13833 1;13836 -1;26221 -1;29414 -1;31815 -1;34196 -1;29954 -1;35961 -1;39825 -1;40201 -1;37146 -1;39607 -1;40052 -1;40695 -1;41515 -1;44473 -1;44599 -1;44680 -1;33681 -1;41269 -1;45176 -1;45457 -1;36426 -1;42403 -1;45739 -1;46257 -1;42241 -1;46466 -1;46601 -1;46676 -1;43106 -1;46865 -1;46927 -1;47015 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13836 B15936.156;26221 B15936.138;29414 B15936.92;31815 B15936.123;34196 B15936.93;29954 B15936.139;35961 B15936.96;39825 B15936.125;40201 B15936.97;37146 B15936.140;39607 B15936.100;40052 B15936.127;40695 B15936.101;41515 B15936.141;44473 B15936.104;44599 B15936.129;44680 B15936.105;33681 B15936.142;41269 B15936.108;45176 B15936.131;45457 B15936.109;36426 B15936.143;42403 B15936.112;45739 B15936.133;46257 B15936.113;42241 B15936.144;46466 B15936.153;46601 B15936.155;46676 B15936.117;43106 B15936.145;46865 B15936.154;46927 B15936.137;47015 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-361351) 16777216, degreeTerms% "13833 1;13836 -1;26221 -1;29414 -1;31815 -1;34196 -1;29954 -1;35961 -1;39825 -1;40201 -1;37146 -1;39607 -1;40052 -1;40695 -1;41515 -1;44473 -1;44599 -1;44680 -1;33681 -1;41269 -1;45176 -1;45457 -1;36426 -1;42403 -1;45739 -1;46257 -1;42241 -1;46466 -1;46601 -1;46676 -1;43106 -1;46865 -1;46927 -1;47015 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-850537) 67108864, degreeTerms% "13833 1;13835 -1;30349 -1;31551 -1;31919 -1;34471 -1;37146 -2;39607 -2;40052 -2;40695 -2;41515 -1;44473 -1;44599 -1;44680 -1;39939 -1;45645 -1;45782 -1;45906 -1;42241 -2;46466 -2;46601 -2;46676 -2;43106 -1;46865 -1;46927 -1;47015 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13835 B15936.89;30349 B15936.150;31551 B15936.98;31919 B15936.126;34471 B15936.99;37146 B15936.140;39607 B15936.100;40052 B15936.127;40695 B15936.101;37146 B15936.147;39607 B15936.102;40052 B15936.128;40695 B15936.103;41515 B15936.141;44473 B15936.104;44599 B15936.129;44680 B15936.105;39939 B15936.151;45645 B15936.114;45782 B15936.134;45906 B15936.115;42241 B15936.144;46466 B15936.153;46601 B15936.155;46676 B15936.117;42241 B15936.149;46466 B15936.118;46601 B15936.136;46676 B15936.119;43106 B15936.145;46865 B15936.154;46927 B15936.137;47015 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13833 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-342615) 33554432, degreeTerms% "13833 1;13834 -1;31004 -1;38405 -1;43960 -1;44977 -1;33681 -2;41269 -2;45176 -2;45457 -2;36426 -1;42403 -1;45739 -1;46257 -1;39939 -1;45645 -1;45782 -1;45906 -1;42241 -2;46466 -2;46601 -2;46676 -2;43106 -1;46865 -1;46927 -1;47015 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13834 B15936.89;31004 B15936.152;38405 B15936.106;43960 B15936.130;44977 B15936.107;33681 B15936.142;41269 B15936.108;45176 B15936.131;45457 B15936.109;33681 B15936.148;41269 B15936.110;45176 B15936.132;45457 B15936.111;36426 B15936.143;42403 B15936.112;45739 B15936.133;46257 B15936.113;39939 B15936.151;45645 B15936.114;45782 B15936.134;45906 B15936.115;42241 B15936.144;46466 B15936.153;46601 B15936.155;46676 B15936.117;42241 B15936.149;46466 B15936.118;46601 B15936.136;46676 B15936.119;43106 B15936.145;46865 B15936.154;46927 B15936.137;47015 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-338499) 33554432, degreeTerms% "13839 1;13845 -1;23078 -1;24018 -1;29415 -1;34197 -1;29426 -1;34209 -1;35963 -1;40203 -1;31542 -1;34461 -1;39606 -1;40694 -1;39619 -1;40704 -1;44474 -1;44681 -1;38406 -1;44978 -1;41272 -1;45460 -1;41322 -1;45473 -1;42409 -1;46260 -1;45627 -1;45896 -1;46467 -1;46677 -1;46473 -1;46690 -1;46866 -1;47016 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13845 B15936.89;23078 B15936.90;24018 B15936.91;29415 B15936.92;34197 B15936.93;29426 B15936.94;34209 B15936.95;35963 B15936.96;40203 B15936.97;31542 B15936.98;34461 B15936.99;39606 B15936.100;40694 B15936.101;39619 B15936.102;40704 B15936.103;44474 B15936.104;44681 B15936.105;38406 B15936.106;44978 B15936.107;41272 B15936.108;45460 B15936.109;41322 B15936.110;45473 B15936.111;42409 B15936.112;46260 B15936.113;45627 B15936.114;45896 B15936.115;46467 B15936.153;46677 B15936.117;46473 B15936.118;46690 B15936.119;46866 B15936.154;47016 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-761607) 67108864, degreeTerms% "13839 1;13844 -1;23354 -1;24018 -1;31816 -1;34197 -1;31838 -1;34209 -1;39826 -1;40203 -1;31915 -1;34461 -1;40051 -1;40694 -1;40060 -1;40704 -1;44600 -1;44681 -1;43961 -1;44978 -1;45178 -1;45460 -1;45228 -1;45473 -1;45743 -1;46260 -1;45775 -1;45896 -1;46601 -1;46677 -1;46610 -1;46690 -1;46928 -1;47016 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13844 B15936.89;23354 B15936.122;24018 B15936.91;31816 B15936.123;34197 B15936.93;31838 B15936.124;34209 B15936.95;39826 B15936.125;40203 B15936.97;31915 B15936.126;34461 B15936.99;40051 B15936.127;40694 B15936.101;40060 B15936.128;40704 B15936.103;44600 B15936.129;44681 B15936.105;43961 B15936.130;44978 B15936.107;45178 B15936.131;45460 B15936.109;45228 B15936.132;45473 B15936.111;45743 B15936.133;46260 B15936.113;45775 B15936.134;45896 B15936.115;46601 B15936.135;46677 B15936.117;46610 B15936.157;46690 B15936.119;46928 B15936.137;47016 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-436869) 67108864, degreeTerms% "13839 1;13843 -1;26223 -1;29415 -1;31816 -1;34197 -1;29959 -1;35963 -1;39826 -1;40203 -1;37143 -1;39606 -1;40051 -1;40694 -1;41518 -1;44474 -1;44600 -1;44681 -1;33684 -1;41272 -1;45178 -1;45460 -1;36431 -1;42409 -1;45743 -1;46260 -1;42241 -1;46467 -1;46601 -1;46677 -1;43112 -1;46866 -1;46928 -1;47016 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13843 B15936.89;26223 B15936.138;29415 B15936.92;31816 B15936.123;34197 B15936.93;29959 B15936.139;35963 B15936.96;39826 B15936.125;40203 B15936.97;37143 B15936.140;39606 B15936.100;40051 B15936.127;40694 B15936.101;41518 B15936.141;44474 B15936.104;44600 B15936.129;44681 B15936.105;33684 B15936.142;41272 B15936.108;45178 B15936.131;45460 B15936.109;36431 B15936.143;42409 B15936.112;45743 B15936.133;46260 B15936.113;42241 B15936.158;46467 B15936.153;46601 B15936.135;46677 B15936.117;43112 B15936.145;46866 B15936.154;46928 B15936.137;47016 B15936.121"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1280513) 67108864, degreeTerms% "13839 1;13842 -1;26263 -1;29426 -1;31838 -1;34209 -1;29959 -1;35963 -1;39826 -1;40203 -1;37180 -1;39619 -1;40060 -1;40704 -1;41518 -1;44474 -1;44600 -1;44681 -1;33733 -1;41322 -1;45228 -1;45473 -1;36431 -1;42409 -1;45743 -1;46260 -1;42270 -1;46473 -1;46610 -1;46690 -1;43112 -1;46866 -1;46928 -1;47016 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13842 B15936.89;26263 B15936.146;29426 B15936.94;31838 B15936.124;34209 B15936.95;29959 B15936.139;35963 B15936.96;39826 B15936.125;40203 B15936.97;37180 B15936.147;39619 B15936.102;40060 B15936.128;40704 B15936.103;41518 B15936.141;44474 B15936.104;44600 B15936.129;44681 B15936.105;33733 B15936.148;41322 B15936.110;45228 B15936.132;45473 B15936.111;36431 B15936.143;42409 B15936.112;45743 B15936.133;46260 B15936.113;42270 B15936.149;46473 B15936.118;46610 B15936.157;46690 B15936.119;43112 B15936.145;46866 B15936.154;46928 B15936.137;47016 B15936.121"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-647239) 33554432, degreeTerms% "13839 1;13841 -1;30327 -1;31542 -1;31915 -1;34461 -1;37143 -1;39606 -1;40051 -1;40694 -1;37180 -1;39619 -1;40060 -1;40704 -1;41518 -1;44474 -1;44600 -1;44681 -1;39928 -1;45627 -1;45775 -1;45896 -1;42241 -1;46467 -1;46601 -1;46677 -1;42270 -1;46473 -1;46610 -1;46690 -1;43112 -1;46866 -1;46928 -1;47016 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13841 B15936.89;30327 B15936.150;31542 B15936.98;31915 B15936.126;34461 B15936.99;37143 B15936.140;39606 B15936.100;40051 B15936.127;40694 B15936.101;37180 B15936.147;39619 B15936.102;40060 B15936.128;40704 B15936.103;41518 B15936.141;44474 B15936.104;44600 B15936.129;44681 B15936.105;39928 B15936.151;45627 B15936.114;45775 B15936.134;45896 B15936.115;42241 B15936.158;46467 B15936.153;46601 B15936.135;46677 B15936.117;42270 B15936.149;46473 B15936.118;46610 B15936.157;46690 B15936.119;43112 B15936.145;46866 B15936.154;46928 B15936.137;47016 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13839 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-321443) 16777216, degreeTerms% "13839 1;13840 -1;31007 -1;38406 -1;43961 -1;44978 -1;33684 -1;41272 -1;45178 -1;45460 -1;33733 -1;41322 -1;45228 -1;45473 -1;36431 -1;42409 -1;45743 -1;46260 -1;39928 -1;45627 -1;45775 -1;45896 -1;42241 -1;46467 -1;46601 -1;46677 -1;42270 -1;46473 -1;46610 -1;46690 -1;43112 -1;46866 -1;46928 -1;47016 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13840 B15936.89;31007 B15936.152;38406 B15936.106;43961 B15936.130;44978 B15936.107;33684 B15936.142;41272 B15936.108;45178 B15936.131;45460 B15936.109;33733 B15936.148;41322 B15936.110;45228 B15936.132;45473 B15936.111;36431 B15936.143;42409 B15936.112;45743 B15936.133;46260 B15936.113;39928 B15936.151;45627 B15936.114;45775 B15936.134;45896 B15936.115;42241 B15936.158;46467 B15936.153;46601 B15936.135;46677 B15936.117;42270 B15936.149;46473 B15936.118;46610 B15936.157;46690 B15936.119;43112 B15936.145;46866 B15936.154;46928 B15936.137;47016 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-208639) 67108864, degreeTerms% "13846 1;13852 -1;23079 -1;24019 -1;29416 -1;34199 -1;29427 -1;34211 -1;35962 -1;40204 -1;31552 -1;34473 -1;39609 -1;40696 -1;39632 -1;40714 -1;44475 -1;44682 -1;38396 -1;44967 -1;41270 -1;45459 -1;41320 -1;45472 -1;42407 -1;46259 -1;45636 -1;45907 -1;46468 -1;46678 -1;46474 -1;46691 -1;46867 -1;47017 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13852 B15936.89;23079 B15936.90;24019 B15936.91;29416 B15936.92;34199 B15936.93;29427 B15936.94;34211 B15936.95;35962 B15936.96;40204 B15936.97;31552 B15936.98;34473 B15936.99;39609 B15936.100;40696 B15936.101;39632 B15936.102;40714 B15936.103;44475 B15936.104;44682 B15936.105;38396 B15936.106;44967 B15936.107;41270 B15936.108;45459 B15936.109;41320 B15936.110;45472 B15936.111;42407 B15936.112;46259 B15936.113;45636 B15936.114;45907 B15936.115;46468 B15936.153;46678 B15936.117;46474 B15936.118;46691 B15936.119;46867 B15936.154;47017 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (118953) 33554432, degreeTerms% "13846 1;13851 -1;23355 -1;24019 -1;31817 -1;34199 -1;31839 -1;34211 -1;39827 -1;40204 -1;31920 -1;34473 -1;40053 -1;40696 -1;40068 -1;40714 -1;44601 -1;44682 -1;43950 -1;44967 -1;45177 -1;45459 -1;45227 -1;45472 -1;45742 -1;46259 -1;45783 -1;45907 -1;46602 -1;46678 -1;46611 -1;46691 -1;46929 -1;47017 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13851 B15936.89;23355 B15936.122;24019 B15936.91;31817 B15936.123;34199 B15936.93;31839 B15936.124;34211 B15936.95;39827 B15936.125;40204 B15936.97;31920 B15936.126;34473 B15936.99;40053 B15936.127;40696 B15936.101;40068 B15936.128;40714 B15936.103;44601 B15936.129;44682 B15936.105;43950 B15936.130;44967 B15936.107;45177 B15936.131;45459 B15936.109;45227 B15936.132;45472 B15936.111;45742 B15936.133;46259 B15936.113;45783 B15936.134;45907 B15936.115;46602 B15936.135;46678 B15936.117;46611 B15936.136;46691 B15936.119;46929 B15936.137;47017 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-416687) 33554432, degreeTerms% "13846 1;13850 -1;26222 -1;29416 -1;31817 -1;34199 -1;29958 -1;35962 -1;39827 -1;40204 -1;37147 -1;39609 -1;40053 -1;40696 -1;41520 -1;44475 -1;44601 -1;44682 -1;33678 -1;41270 -1;45177 -1;45459 -1;36429 -1;42407 -1;45742 -1;46259 -1;42238 -1;46468 -1;46602 -1;46678 -1;43109 -1;46867 -1;46929 -1;47017 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13850 B15936.89;26222 B15936.138;29416 B15936.92;31817 B15936.123;34199 B15936.93;29958 B15936.139;35962 B15936.96;39827 B15936.125;40204 B15936.97;37147 B15936.140;39609 B15936.100;40053 B15936.127;40696 B15936.101;41520 B15936.141;44475 B15936.104;44601 B15936.129;44682 B15936.105;33678 B15936.142;41270 B15936.108;45177 B15936.131;45459 B15936.109;36429 B15936.143;42407 B15936.112;45742 B15936.133;46259 B15936.113;42238 B15936.144;46468 B15936.153;46602 B15936.135;46678 B15936.117;43109 B15936.145;46867 B15936.154;46929 B15936.137;47017 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-40173) 33554432, degreeTerms% "13846 1;13849 -1;26262 -1;29427 -1;31839 -1;34211 -1;29958 -1;35962 -1;39827 -1;40204 -1;37196 -1;39632 -1;40068 -1;40714 -1;41520 -1;44475 -1;44601 -1;44682 -1;33715 -1;41320 -1;45227 -1;45472 -1;36429 -1;42407 -1;45742 -1;46259 -1;42256 -1;46474 -1;46611 -1;46691 -1;43109 -1;46867 -1;46929 -1;47017 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13849 B15936.89;26262 B15936.146;29427 B15936.94;31839 B15936.124;34211 B15936.95;29958 B15936.139;35962 B15936.96;39827 B15936.125;40204 B15936.97;37196 B15936.147;39632 B15936.102;40068 B15936.128;40714 B15936.103;41520 B15936.141;44475 B15936.104;44601 B15936.129;44682 B15936.105;33715 B15936.148;41320 B15936.110;45227 B15936.132;45472 B15936.111;36429 B15936.143;42407 B15936.112;45742 B15936.133;46259 B15936.113;42256 B15936.149;46474 B15936.118;46611 B15936.136;46691 B15936.119;43109 B15936.145;46867 B15936.154;46929 B15936.137;47017 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-103561) 16777216, degreeTerms% "13846 1;13848 -1;30350 -1;31552 -1;31920 -1;34473 -1;37147 -1;39609 -1;40053 -1;40696 -1;37196 -1;39632 -1;40068 -1;40714 -1;41520 -1;44475 -1;44601 -1;44682 -1;39899 -1;45636 -1;45783 -1;45907 -1;42238 -1;46468 -1;46602 -1;46678 -1;42256 -1;46474 -1;46611 -1;46691 -1;43109 -1;46867 -1;46929 -1;47017 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13848 B15936.89;30350 B15936.150;31552 B15936.98;31920 B15936.126;34473 B15936.99;37147 B15936.140;39609 B15936.100;40053 B15936.127;40696 B15936.101;37196 B15936.147;39632 B15936.102;40068 B15936.128;40714 B15936.103;41520 B15936.141;44475 B15936.104;44601 B15936.129;44682 B15936.105;39899 B15936.151;45636 B15936.114;45783 B15936.134;45907 B15936.115;42238 B15936.144;46468 B15936.153;46602 B15936.135;46678 B15936.117;42256 B15936.149;46474 B15936.118;46611 B15936.136;46691 B15936.119;43109 B15936.145;46867 B15936.154;46929 B15936.137;47017 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13846 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-419677) 33554432, degreeTerms% "13846 1;13847 -1;30979 -1;38396 -1;43950 -1;44967 -1;33678 -1;41270 -1;45177 -1;45459 -1;33715 -1;41320 -1;45227 -1;45472 -1;36429 -1;42407 -1;45742 -1;46259 -1;39899 -1;45636 -1;45783 -1;45907 -1;42238 -1;46468 -1;46602 -1;46678 -1;42256 -1;46474 -1;46611 -1;46691 -1;43109 -1;46867 -1;46929 -1;47017 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13847 B15936.89;30979 B15936.152;38396 B15936.106;43950 B15936.130;44967 B15936.107;33678 B15936.142;41270 B15936.108;45177 B15936.131;45459 B15936.109;33715 B15936.148;41320 B15936.110;45227 B15936.132;45472 B15936.111;36429 B15936.143;42407 B15936.112;45742 B15936.133;46259 B15936.113;39899 B15936.151;45636 B15936.114;45783 B15936.134;45907 B15936.115;42238 B15936.144;46468 B15936.153;46602 B15936.135;46678 B15936.117;42256 B15936.149;46474 B15936.118;46611 B15936.136;46691 B15936.119;43109 B15936.145;46867 B15936.154;46929 B15936.137;47017 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1537479) 67108864, degreeTerms% "13853 1;13859 -1;23081 -1;24020 -1;29418 -1;34200 -1;29433 -1;34213 -1;35965 -1;40205 -1;31557 -1;34474 -1;39610 -1;40697 -1;39634 -1;40716 -1;44476 -1;44683 -1;38411 -1;44980 -1;41266 -1;45462 -1;41323 -1;45478 -1;42401 -1;46263 -1;45652 -1;45909 -1;46468 -1;46683 -1;46479 -1;46697 -1;46867 -1;47018 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13859 B15936.89;23081 B15936.90;24020 B15936.91;29418 B15936.92;34200 B15936.93;29433 B15936.94;34213 B15936.95;35965 B15936.96;40205 B15936.97;31557 B15936.98;34474 B15936.99;39610 B15936.100;40697 B15936.101;39634 B15936.102;40716 B15936.103;44476 B15936.104;44683 B15936.105;38411 B15936.106;44980 B15936.107;41266 B15936.108;45462 B15936.109;41323 B15936.110;45478 B15936.111;42401 B15936.112;46263 B15936.113;45652 B15936.114;45909 B15936.115;46468 B15936.116;46683 B15936.117;46479 B15936.118;46697 B15936.119;46867 B15936.120;47018 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-720349) 33554432, degreeTerms% "13853 1;13858 -1;23332 -1;24020 -1;31773 -1;34200 -1;31788 -1;34213 -1;39828 -1;40205 -1;31902 -1;34474 -1;40008 -1;40697 -1;40022 -1;40716 -1;44602 -1;44683 -1;43935 -1;44980 -1;45173 -1;45462 -1;45229 -1;45478 -1;45737 -1;46263 -1;45785 -1;45909 -1;46604 -1;46683 -1;46617 -1;46697 -1;46930 -1;47018 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13858 B15936.89;23332 B15936.122;24020 B15936.91;31773 B15936.123;34200 B15936.93;31788 B15936.124;34213 B15936.95;39828 B15936.125;40205 B15936.97;31902 B15936.126;34474 B15936.99;40008 B15936.127;40697 B15936.101;40022 B15936.128;40716 B15936.103;44602 B15936.129;44683 B15936.105;43935 B15936.130;44980 B15936.107;45173 B15936.131;45462 B15936.109;45229 B15936.132;45478 B15936.111;45737 B15936.133;46263 B15936.113;45785 B15936.134;45909 B15936.115;46604 B15936.135;46683 B15936.117;46617 B15936.136;46697 B15936.119;46930 B15936.137;47018 B15936.121"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1139809) 33554432, degreeTerms% "13853 1;13857 -1;26218 -1;29418 -1;31773 -1;34200 -1;29951 -1;35965 -1;39828 -1;40205 -1;37140 -1;39610 -1;40008 -1;40697 -1;41513 -1;44476 -1;44602 -1;44683 -1;33676 -1;41266 -1;45173 -1;45462 -1;36425 -1;42401 -1;45737 -1;46263 -1;42237 -1;46468 -1;46604 -1;46683 -1;43105 -1;46867 -1;46930 -1;47018 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13857 B15936.89;26218 B15936.138;29418 B15936.92;31773 B15936.123;34200 B15936.93;29951 B15936.139;35965 B15936.96;39828 B15936.125;40205 B15936.97;37140 B15936.140;39610 B15936.100;40008 B15936.127;40697 B15936.101;41513 B15936.141;44476 B15936.104;44602 B15936.129;44683 B15936.105;33676 B15936.142;41266 B15936.108;45173 B15936.131;45462 B15936.109;36425 B15936.143;42401 B15936.112;45737 B15936.133;46263 B15936.113;42237 B15936.158;46468 B15936.116;46604 B15936.135;46683 B15936.117;43105 B15936.145;46867 B15936.120;46930 B15936.137;47018 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1839051) 67108864, degreeTerms% "13853 1;13856 -1;26264 -1;29433 -1;31788 -1;34213 -1;29951 -1;35965 -1;39828 -1;40205 -1;37197 -1;39634 -1;40022 -1;40716 -1;41513 -1;44476 -1;44602 -1;44683 -1;33732 -1;41323 -1;45229 -1;45478 -1;36425 -1;42401 -1;45737 -1;46263 -1;42269 -1;46479 -1;46617 -1;46697 -1;43105 -1;46867 -1;46930 -1;47018 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13856 B15936.89;26264 B15936.146;29433 B15936.94;31788 B15936.124;34213 B15936.95;29951 B15936.139;35965 B15936.96;39828 B15936.125;40205 B15936.97;37197 B15936.147;39634 B15936.102;40022 B15936.128;40716 B15936.103;41513 B15936.141;44476 B15936.104;44602 B15936.129;44683 B15936.105;33732 B15936.148;41323 B15936.110;45229 B15936.132;45478 B15936.111;36425 B15936.143;42401 B15936.112;45737 B15936.133;46263 B15936.113;42269 B15936.149;46479 B15936.118;46617 B15936.136;46697 B15936.119;43105 B15936.145;46867 B15936.120;46930 B15936.137;47018 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-971229) 33554432, degreeTerms% "13853 1;13855 -1;30351 -1;31557 -1;31902 -1;34474 -1;37140 -1;39610 -1;40008 -1;40697 -1;37197 -1;39634 -1;40022 -1;40716 -1;41513 -1;44476 -1;44602 -1;44683 -1;39938 -1;45652 -1;45785 -1;45909 -1;42237 -1;46468 -1;46604 -1;46683 -1;42269 -1;46479 -1;46617 -1;46697 -1;43105 -1;46867 -1;46930 -1;47018 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13855 B15936.89;30351 B15936.150;31557 B15936.98;31902 B15936.126;34474 B15936.99;37140 B15936.140;39610 B15936.100;40008 B15936.127;40697 B15936.101;37197 B15936.147;39634 B15936.102;40022 B15936.128;40716 B15936.103;41513 B15936.141;44476 B15936.104;44602 B15936.129;44683 B15936.105;39938 B15936.151;45652 B15936.114;45785 B15936.134;45909 B15936.115;42237 B15936.158;46468 B15936.116;46604 B15936.135;46683 B15936.117;42269 B15936.149;46479 B15936.118;46617 B15936.136;46697 B15936.119;43105 B15936.145;46867 B15936.120;46930 B15936.137;47018 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13853 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1239111) 33554432, degreeTerms% "13853 1;13854 -1;31003 -1;38411 -1;43935 -1;44980 -1;33676 -1;41266 -1;45173 -1;45462 -1;33732 -1;41323 -1;45229 -1;45478 -1;36425 -1;42401 -1;45737 -1;46263 -1;39938 -1;45652 -1;45785 -1;45909 -1;42237 -1;46468 -1;46604 -1;46683 -1;42269 -1;46479 -1;46617 -1;46697 -1;43105 -1;46867 -1;46930 -1;47018 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13854 B15936.89;31003 B15936.152;38411 B15936.106;43935 B15936.130;44980 B15936.107;33676 B15936.142;41266 B15936.108;45173 B15936.131;45462 B15936.109;33732 B15936.148;41323 B15936.110;45229 B15936.132;45478 B15936.111;36425 B15936.143;42401 B15936.112;45737 B15936.133;46263 B15936.113;39938 B15936.151;45652 B15936.114;45785 B15936.134;45909 B15936.115;42237 B15936.158;46468 B15936.116;46604 B15936.135;46683 B15936.117;42269 B15936.149;46479 B15936.118;46617 B15936.136;46697 B15936.119;43105 B15936.145;46867 B15936.120;46930 B15936.137;47018 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-541671) 67108864, degreeTerms% "13860 1;13866 -1;23082 -1;24021 -1;29422 -1;34201 -1;29429 -1;34212 -1;35967 -1;40206 -1;31558 -1;34475 -1;39611 -1;40698 -1;39633 -1;40715 -1;44477 -1;44684 -1;38413 -1;44981 -1;41273 -1;45465 -1;41292 -1;45475 -1;42405 -1;46266 -1;45653 -1;45910 -1;46470 -1;46684 -1;46478 -1;46696 -1;46870 -1;47019 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13866 B15936.89;23082 B15936.90;24021 B15936.91;29422 B15936.92;34201 B15936.93;29429 B15936.94;34212 B15936.95;35967 B15936.96;40206 B15936.97;31558 B15936.98;34475 B15936.99;39611 B15936.100;40698 B15936.101;39633 B15936.102;40715 B15936.103;44477 B15936.104;44684 B15936.105;38413 B15936.106;44981 B15936.107;41273 B15936.108;45465 B15936.109;41292 B15936.110;45475 B15936.111;42405 B15936.112;46266 B15936.113;45653 B15936.114;45910 B15936.115;46470 B15936.116;46684 B15936.117;46478 B15936.118;46696 B15936.119;46870 B15936.120;47019 B15936.121"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-861079) 67108864, degreeTerms% "13860 1;13865 -1;23333 -1;24021 -1;31784 -1;34201 -1;31777 -1;34212 -1;39829 -1;40206 -1;31903 -1;34475 -1;40020 -1;40698 -1;40010 -1;40715 -1;44603 -1;44684 -1;43936 -1;44981 -1;45179 -1;45465 -1;45199 -1;45475 -1;45740 -1;46266 -1;45786 -1;45910 -1;46605 -1;46684 -1;46616 -1;46696 -1;46931 -1;47019 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13865 B15936.89;23333 B15936.159;24021 B15936.91;31784 B15936.123;34201 B15936.93;31777 B15936.124;34212 B15936.95;39829 B15936.125;40206 B15936.97;31903 B15936.160;34475 B15936.99;40020 B15936.127;40698 B15936.101;40010 B15936.128;40715 B15936.103;44603 B15936.129;44684 B15936.105;43936 B15936.161;44981 B15936.107;45179 B15936.131;45465 B15936.109;45199 B15936.132;45475 B15936.111;45740 B15936.133;46266 B15936.113;45786 B15936.134;45910 B15936.115;46605 B15936.135;46684 B15936.117;46616 B15936.136;46696 B15936.119;46931 B15936.137;47019 B15936.121"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-20319) 4194304, degreeTerms% "13860 1;13864 -1;26224 -1;29422 -1;31784 -1;34201 -1;29955 -1;35967 -1;39829 -1;40206 -1;37148 -1;39611 -1;40020 -1;40698 -1;41516 -1;44477 -1;44603 -1;44684 -1;33683 -1;41273 -1;45179 -1;45465 -1;36428 -1;42405 -1;45740 -1;46266 -1;42242 -1;46470 -1;46605 -1;46684 -1;43108 -1;46870 -1;46931 -1;47019 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13864 B15936.89;26224 B15936.138;29422 B15936.92;31784 B15936.123;34201 B15936.93;29955 B15936.139;35967 B15936.96;39829 B15936.125;40206 B15936.97;37148 B15936.140;39611 B15936.100;40020 B15936.127;40698 B15936.101;41516 B15936.141;44477 B15936.104;44603 B15936.129;44684 B15936.105;33683 B15936.142;41273 B15936.108;45179 B15936.131;45465 B15936.109;36428 B15936.143;42405 B15936.112;45740 B15936.133;46266 B15936.113;42242 B15936.144;46470 B15936.116;46605 B15936.135;46684 B15936.117;43108 B15936.145;46870 B15936.120;46931 B15936.137;47019 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-235681) 16777216, degreeTerms% "13860 1;13863 -1;26240 -1;29429 -1;31777 -1;34212 -1;29955 -1;35967 -1;39829 -1;40206 -1;37156 -1;39633 -1;40010 -1;40715 -1;41516 -1;44477 -1;44603 -1;44684 -1;33700 -1;41292 -1;45199 -1;45475 -1;36428 -1;42405 -1;45740 -1;46266 -1;42251 -1;46478 -1;46616 -1;46696 -1;43108 -1;46870 -1;46931 -1;47019 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13863 B15936.89;26240 B15936.146;29429 B15936.94;31777 B15936.124;34212 B15936.95;29955 B15936.139;35967 B15936.96;39829 B15936.125;40206 B15936.97;37156 B15936.147;39633 B15936.102;40010 B15936.128;40715 B15936.103;41516 B15936.141;44477 B15936.104;44603 B15936.129;44684 B15936.105;33700 B15936.148;41292 B15936.110;45199 B15936.132;45475 B15936.111;36428 B15936.143;42405 B15936.112;45740 B15936.133;46266 B15936.113;42251 B15936.162;46478 B15936.118;46616 B15936.136;46696 B15936.119;43108 B15936.145;46870 B15936.120;46931 B15936.137;47019 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-240373) 33554432, degreeTerms% "13860 1;13862 -1;30352 -1;31558 -1;31903 -1;34475 -1;37148 -1;39611 -1;40020 -1;40698 -1;37156 -1;39633 -1;40010 -1;40715 -1;41516 -1;44477 -1;44603 -1;44684 -1;39940 -1;45653 -1;45786 -1;45910 -1;42242 -1;46470 -1;46605 -1;46684 -1;42251 -1;46478 -1;46616 -1;46696 -1;43108 -1;46870 -1;46931 -1;47019 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13862 B15936.89;30352 B15936.150;31558 B15936.98;31903 B15936.160;34475 B15936.99;37148 B15936.140;39611 B15936.100;40020 B15936.127;40698 B15936.101;37156 B15936.147;39633 B15936.102;40010 B15936.128;40715 B15936.103;41516 B15936.141;44477 B15936.104;44603 B15936.129;44684 B15936.105;39940 B15936.151;45653 B15936.114;45786 B15936.134;45910 B15936.115;42242 B15936.144;46470 B15936.116;46605 B15936.135;46684 B15936.117;42251 B15936.162;46478 B15936.118;46616 B15936.136;46696 B15936.119;43108 B15936.145;46870 B15936.120;46931 B15936.137;47019 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13860 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-25353) 16777216, degreeTerms% "13860 1;13861 -1;31006 -1;38413 -1;43936 -1;44981 -1;33683 -1;41273 -1;45179 -1;45465 -1;33700 -1;41292 -1;45199 -1;45475 -1;36428 -1;42405 -1;45740 -1;46266 -1;39940 -1;45653 -1;45786 -1;45910 -1;42242 -1;46470 -1;46605 -1;46684 -1;42251 -1;46478 -1;46616 -1;46696 -1;43108 -1;46870 -1;46931 -1;47019 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13861 B15936.89;31006 B15936.152;38413 B15936.106;43936 B15936.161;44981 B15936.107;33683 B15936.142;41273 B15936.108;45179 B15936.131;45465 B15936.109;33700 B15936.148;41292 B15936.110;45199 B15936.132;45475 B15936.111;36428 B15936.143;42405 B15936.112;45740 B15936.133;46266 B15936.113;39940 B15936.151;45653 B15936.114;45786 B15936.134;45910 B15936.115;42242 B15936.144;46470 B15936.116;46605 B15936.135;46684 B15936.117;42251 B15936.162;46478 B15936.118;46616 B15936.136;46696 B15936.119;43108 B15936.145;46870 B15936.120;46931 B15936.137;47019 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-20263) 16777216, degreeTerms% "13867 1;13873 -1;23083 -1;24022 -1;29423 -1;34203 -1;29434 -1;34215 -1;35969 -1;40208 -1;31559 -1;34477 -1;39612 -1;40699 -1;39635 -1;40718 -1;44478 -1;44685 -1;38408 -1;44979 -1;41275 -1;45468 -1;41325 -1;45481 -1;42411 -1;46270 -1;45650 -1;45911 -1;46471 -1;46685 -1;46480 -1;46698 -1;46871 -1;47020 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13873 B15936.89;23083 B15936.90;24022 B15936.91;29423 B15936.92;34203 B15936.93;29434 B15936.94;34215 B15936.95;35969 B15936.96;40208 B15936.97;31559 B15936.98;34477 B15936.99;39612 B15936.100;40699 B15936.101;39635 B15936.102;40718 B15936.103;44478 B15936.104;44685 B15936.105;38408 B15936.106;44979 B15936.107;41275 B15936.108;45468 B15936.109;41325 B15936.110;45481 B15936.111;42411 B15936.112;46270 B15936.113;45650 B15936.114;45911 B15936.115;46471 B15936.116;46685 B15936.117;46480 B15936.118;46698 B15936.119;46871 B15936.120;47020 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-81245) 67108864, degreeTerms% "13867 1;13872 -1;23341 -1;24022 -1;31794 -1;34203 -1;31798 -1;34215 -1;39831 -1;40208 -1;31911 -1;34477 -1;40041 -1;40699 -1;40043 -1;40718 -1;44605 -1;44685 -1;43926 -1;44979 -1;45181 -1;45468 -1;45231 -1;45481 -1;45744 -1;46270 -1;45787 -1;45911 -1;46606 -1;46685 -1;46618 -1;46698 -1;46932 -1;47020 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13872 B15936.89;23341 B15936.122;24022 B15936.91;31794 B15936.123;34203 B15936.93;31798 B15936.124;34215 B15936.95;39831 B15936.125;40208 B15936.97;31911 B15936.163;34477 B15936.99;40041 B15936.127;40699 B15936.101;40043 B15936.128;40718 B15936.103;44605 B15936.129;44685 B15936.105;43926 B15936.130;44979 B15936.107;45181 B15936.131;45468 B15936.109;45231 B15936.132;45481 B15936.111;45744 B15936.133;46270 B15936.113;45787 B15936.134;45911 B15936.115;46606 B15936.135;46685 B15936.117;46618 B15936.136;46698 B15936.119;46932 B15936.137;47020 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (112141) 67108864, degreeTerms% "13867 1;13871 -1;26226 -1;29423 -1;31794 -1;34203 -1;29960 -1;35969 -1;39831 -1;40208 -1;37149 -1;39612 -1;40041 -1;40699 -1;41521 -1;44478 -1;44605 -1;44685 -1;33679 -1;41275 -1;45181 -1;45468 -1;36430 -1;42411 -1;45744 -1;46270 -1;42239 -1;46471 -1;46606 -1;46685 -1;43111 -1;46871 -1;46932 -1;47020 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13871 B15936.89;26226 B15936.138;29423 B15936.92;31794 B15936.123;34203 B15936.93;29960 B15936.139;35969 B15936.96;39831 B15936.125;40208 B15936.97;37149 B15936.140;39612 B15936.100;40041 B15936.127;40699 B15936.101;41521 B15936.141;44478 B15936.104;44605 B15936.129;44685 B15936.105;33679 B15936.142;41275 B15936.108;45181 B15936.131;45468 B15936.109;36430 B15936.143;42411 B15936.112;45744 B15936.133;46270 B15936.113;42239 B15936.158;46471 B15936.116;46606 B15936.135;46685 B15936.117;43111 B15936.145;46871 B15936.120;46932 B15936.137;47020 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-123139) 16777216, degreeTerms% "13867 1;13870 -1;26266 -1;29434 -1;31798 -1;34215 -1;29960 -1;35969 -1;39831 -1;40208 -1;37198 -1;39635 -1;40043 -1;40718 -1;41521 -1;44478 -1;44605 -1;44685 -1;33721 -1;41325 -1;45231 -1;45481 -1;36430 -1;42411 -1;45744 -1;46270 -1;42263 -1;46480 -1;46618 -1;46698 -1;43111 -1;46871 -1;46932 -1;47020 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13870 B15936.89;26266 B15936.146;29434 B15936.94;31798 B15936.124;34215 B15936.95;29960 B15936.139;35969 B15936.96;39831 B15936.125;40208 B15936.97;37198 B15936.147;39635 B15936.102;40043 B15936.128;40718 B15936.103;41521 B15936.141;44478 B15936.104;44605 B15936.129;44685 B15936.105;33721 B15936.148;41325 B15936.110;45231 B15936.132;45481 B15936.111;36430 B15936.143;42411 B15936.112;45744 B15936.133;46270 B15936.113;42263 B15936.162;46480 B15936.118;46618 B15936.136;46698 B15936.119;43111 B15936.145;46871 B15936.120;46932 B15936.137;47020 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (60089) 67108864, degreeTerms% "13867 1;13869 -1;30353 -1;31559 -1;31911 -1;34477 -1;37149 -1;39612 -1;40041 -1;40699 -1;37198 -1;39635 -1;40043 -1;40718 -1;41521 -1;44478 -1;44605 -1;44685 -1;39907 -1;45650 -1;45787 -1;45911 -1;42239 -1;46471 -1;46606 -1;46685 -1;42263 -1;46480 -1;46618 -1;46698 -1;43111 -1;46871 -1;46932 -1;47020 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13869 B15936.89;30353 B15936.150;31559 B15936.98;31911 B15936.163;34477 B15936.99;37149 B15936.140;39612 B15936.100;40041 B15936.127;40699 B15936.101;37198 B15936.147;39635 B15936.102;40043 B15936.128;40718 B15936.103;41521 B15936.141;44478 B15936.104;44605 B15936.129;44685 B15936.105;39907 B15936.151;45650 B15936.114;45787 B15936.134;45911 B15936.115;42239 B15936.158;46471 B15936.116;46606 B15936.135;46685 B15936.117;42263 B15936.162;46480 B15936.118;46618 B15936.136;46698 B15936.119;43111 B15936.145;46871 B15936.120;46932 B15936.137;47020 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13867 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-338371) 33554432, degreeTerms% "13867 1;13868 -1;30986 -1;38408 -1;43926 -1;44979 -1;33679 -1;41275 -1;45181 -1;45468 -1;33721 -1;41325 -1;45231 -1;45481 -1;36430 -1;42411 -1;45744 -1;46270 -1;39907 -1;45650 -1;45787 -1;45911 -1;42239 -1;46471 -1;46606 -1;46685 -1;42263 -1;46480 -1;46618 -1;46698 -1;43111 -1;46871 -1;46932 -1;47020 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13868 B15936.89;30986 B15936.152;38408 B15936.106;43926 B15936.130;44979 B15936.107;33679 B15936.142;41275 B15936.108;45181 B15936.131;45468 B15936.109;33721 B15936.148;41325 B15936.110;45231 B15936.132;45481 B15936.111;36430 B15936.143;42411 B15936.112;45744 B15936.133;46270 B15936.113;39907 B15936.151;45650 B15936.114;45787 B15936.134;45911 B15936.115;42239 B15936.158;46471 B15936.116;46606 B15936.135;46685 B15936.117;42263 B15936.162;46480 B15936.118;46618 B15936.136;46698 B15936.119;43111 B15936.145;46871 B15936.120;46932 B15936.137;47020 B15936.121"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-14199) 4194304, degreeTerms% "13874 1;13880 -1;23084 -1;24023 -1;29419 -1;34204 -1;29430 -1;34216 -1;35964 -1;40209 -1;31560 -1;34481 -1;39614 -1;40701 -1;39637 -1;40720 -1;44479 -1;44686 -1;38410 -1;44983 -1;41265 -1;45461 -1;41281 -1;45474 -1;42390 -1;46261 -1;45654 -1;45916 -1;46452 -1;46686 -1;46456 -1;46699 -1;46857 -1;47021 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13880 B15936.89;23084 B15936.90;24023 B15936.91;29419 B15936.92;34204 B15936.93;29430 B15936.94;34216 B15936.95;35964 B15936.96;40209 B15936.97;31560 B15936.98;34481 B15936.99;39614 B15936.100;40701 B15936.101;39637 B15936.102;40720 B15936.103;44479 B15936.104;44686 B15936.105;38410 B15936.106;44983 B15936.107;41265 B15936.108;45461 B15936.109;41281 B15936.110;45474 B15936.111;42390 B15936.112;46261 B15936.113;45654 B15936.114;45916 B15936.115;46452 B15936.116;46686 B15936.117;46456 B15936.164;46699 B15936.119;46857 B15936.120;47021 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-390049) 67108864, degreeTerms% "13874 1;13879 -1;23356 -1;24023 -1;31812 -1;34204 -1;31822 -1;34216 -1;39832 -1;40209 -1;31924 -1;34481 -1;40055 -1;40701 -1;40070 -1;40720 -1;44606 -1;44686 -1;43962 -1;44983 -1;45172 -1;45461 -1;45188 -1;45474 -1;45729 -1;46261 -1;45792 -1;45916 -1;46607 -1;46686 -1;46619 -1;46699 -1;46933 -1;47021 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13879 B15936.89;23356 B15936.122;24023 B15936.91;31812 B15936.123;34204 B15936.93;31822 B15936.124;34216 B15936.95;39832 B15936.125;40209 B15936.97;31924 B15936.126;34481 B15936.99;40055 B15936.127;40701 B15936.101;40070 B15936.128;40720 B15936.103;44606 B15936.129;44686 B15936.105;43962 B15936.130;44983 B15936.107;45172 B15936.131;45461 B15936.109;45188 B15936.132;45474 B15936.111;45729 B15936.133;46261 B15936.113;45792 B15936.134;45916 B15936.115;46607 B15936.155;46686 B15936.117;46619 B15936.136;46699 B15936.119;46933 B15936.137;47021 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-38265) 16777216, degreeTerms% "13874 1;13878 -1;26217 -1;29419 -1;31812 -1;34204 -1;29943 -1;35964 -1;39832 -1;40209 -1;37141 -1;39614 -1;40055 -1;40701 -1;41493 -1;44479 -1;44606 -1;44686 -1;33663 -1;41265 -1;45172 -1;45461 -1;36417 -1;42390 -1;45729 -1;46261 -1;42225 -1;46452 -1;46607 -1;46686 -1;43089 -1;46857 -1;46933 -1;47021 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13878 B15936.89;26217 B15936.138;29419 B15936.92;31812 B15936.123;34204 B15936.93;29943 B15936.139;35964 B15936.96;39832 B15936.125;40209 B15936.97;37141 B15936.140;39614 B15936.100;40055 B15936.127;40701 B15936.101;41493 B15936.141;44479 B15936.104;44606 B15936.129;44686 B15936.105;33663 B15936.142;41265 B15936.108;45172 B15936.131;45461 B15936.109;36417 B15936.143;42390 B15936.112;45729 B15936.133;46261 B15936.113;42225 B15936.144;46452 B15936.116;46607 B15936.155;46686 B15936.117;43089 B15936.145;46857 B15936.120;46933 B15936.137;47021 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-171725) 33554432, degreeTerms% "13874 1;13877 -1;26231 -1;29430 -1;31822 -1;34216 -1;29943 -1;35964 -1;39832 -1;40209 -1;37165 -1;39637 -1;40070 -1;40720 -1;41493 -1;44479 -1;44606 -1;44686 -1;33670 -1;41281 -1;45188 -1;45474 -1;36417 -1;42390 -1;45729 -1;46261 -1;42232 -1;46456 -1;46619 -1;46699 -1;43089 -1;46857 -1;46933 -1;47021 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13877 B15936.89;26231 B15936.146;29430 B15936.94;31822 B15936.124;34216 B15936.95;29943 B15936.139;35964 B15936.96;39832 B15936.125;40209 B15936.97;37165 B15936.147;39637 B15936.102;40070 B15936.128;40720 B15936.103;41493 B15936.141;44479 B15936.104;44606 B15936.129;44686 B15936.105;33670 B15936.148;41281 B15936.110;45188 B15936.132;45474 B15936.111;36417 B15936.143;42390 B15936.112;45729 B15936.133;46261 B15936.113;42232 B15936.149;46456 B15936.164;46619 B15936.136;46699 B15936.119;43089 B15936.145;46857 B15936.120;46933 B15936.137;47021 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-145393) 67108864, degreeTerms% "13874 1;13876 -1;30354 -1;31560 -1;31924 -1;34481 -1;37141 -1;39614 -1;40055 -1;40701 -1;37165 -1;39637 -1;40070 -1;40720 -1;41493 -1;44479 -1;44606 -1;44686 -1;39935 -1;45654 -1;45792 -1;45916 -1;42225 -1;46452 -1;46607 -1;46686 -1;42232 -1;46456 -1;46619 -1;46699 -1;43089 -1;46857 -1;46933 -1;47021 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13876 B15936.89;30354 B15936.150;31560 B15936.98;31924 B15936.126;34481 B15936.99;37141 B15936.140;39614 B15936.100;40055 B15936.127;40701 B15936.101;37165 B15936.147;39637 B15936.102;40070 B15936.128;40720 B15936.103;41493 B15936.141;44479 B15936.104;44606 B15936.129;44686 B15936.105;39935 B15936.151;45654 B15936.114;45792 B15936.134;45916 B15936.115;42225 B15936.144;46452 B15936.116;46607 B15936.155;46686 B15936.117;42232 B15936.149;46456 B15936.164;46619 B15936.136;46699 B15936.119;43089 B15936.145;46857 B15936.120;46933 B15936.137;47021 B15936.121"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13874 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-554627) 67108864, degreeTerms% "13874 1;13875 -1;30997 -1;38410 -1;43962 -1;44983 -1;33663 -1;41265 -1;45172 -1;45461 -1;33670 -1;41281 -1;45188 -1;45474 -1;36417 -1;42390 -1;45729 -1;46261 -1;39935 -1;45654 -1;45792 -1;45916 -1;42225 -1;46452 -1;46607 -1;46686 -1;42232 -1;46456 -1;46619 -1;46699 -1;43089 -1;46857 -1;46933 -1;47021 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13875 B15936.89;30997 B15936.152;38410 B15936.106;43962 B15936.130;44983 B15936.107;33663 B15936.142;41265 B15936.108;45172 B15936.131;45461 B15936.109;33670 B15936.148;41281 B15936.110;45188 B15936.132;45474 B15936.111;36417 B15936.143;42390 B15936.112;45729 B15936.133;46261 B15936.113;39935 B15936.151;45654 B15936.114;45792 B15936.134;45916 B15936.115;42225 B15936.144;46452 B15936.116;46607 B15936.155;46686 B15936.117;42232 B15936.149;46456 B15936.164;46619 B15936.136;46699 B15936.119;43089 B15936.145;46857 B15936.120;46933 B15936.137;47021 B15936.121"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-545271) 33554432, degreeTerms% "13881 1;13887 -1;23085 -1;24024 -1;29420 -1;34205 -1;29435 -1;34219 -1;35966 -1;40211 -1;31554 -1;34478 -1;39613 -1;40700 -1;39639 -1;40722 -1;44480 -1;44687 -1;38412 -1;44984 -1;41268 -1;45464 -1;41324 -1;45479 -1;42402 -1;46264 -1;45647 -1;45914 -1;46467 -1;46687 -1;46482 -1;46701 -1;46866 -1;47022 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13887 B15936.89;23085 B15936.90;24024 B15936.91;29420 B15936.92;34205 B15936.93;29435 B15936.94;34219 B15936.95;35966 B15936.96;40211 B15936.97;31554 B15936.98;34478 B15936.99;39613 B15936.100;40700 B15936.101;39639 B15936.102;40722 B15936.103;44480 B15936.104;44687 B15936.105;38412 B15936.106;44984 B15936.107;41268 B15936.108;45464 B15936.109;41324 B15936.110;45479 B15936.111;42402 B15936.112;46264 B15936.113;45647 B15936.114;45914 B15936.115;46467 B15936.116;46687 B15936.117;46482 B15936.118;46701 B15936.119;46866 B15936.120;47022 B15936.121"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-926997) 67108864, degreeTerms% "13881 1;13886 -1;23357 -1;24024 -1;31813 -1;34205 -1;31840 -1;34219 -1;39834 -1;40211 -1;31921 -1;34478 -1;40054 -1;40700 -1;40072 -1;40722 -1;44608 -1;44687 -1;43963 -1;44984 -1;45175 -1;45464 -1;45230 -1;45479 -1;45738 -1;46264 -1;45790 -1;45914 -1;46607 -1;46687 -1;46621 -1;46701 -1;46934 -1;47022 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13886 B15936.89;23357 B15936.122;24024 B15936.91;31813 B15936.123;34205 B15936.93;31840 B15936.124;34219 B15936.95;39834 B15936.125;40211 B15936.97;31921 B15936.126;34478 B15936.99;40054 B15936.127;40700 B15936.101;40072 B15936.128;40722 B15936.103;44608 B15936.129;44687 B15936.105;43963 B15936.130;44984 B15936.107;45175 B15936.131;45464 B15936.109;45230 B15936.132;45479 B15936.111;45738 B15936.133;46264 B15936.113;45790 B15936.165;45914 B15936.115;46607 B15936.135;46687 B15936.117;46621 B15936.136;46701 B15936.119;46934 B15936.137;47022 B15936.121"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-365021) 33554432, degreeTerms% "13881 1;13885 -1;26219 -1;29420 -1;31813 -1;34205 -1;29952 -1;35966 -1;39834 -1;40211 -1;37128 -1;39613 -1;40054 -1;40700 -1;41501 -1;44480 -1;44608 -1;44687 -1;33675 -1;41268 -1;45175 -1;45464 -1;36424 -1;42402 -1;45738 -1;46264 -1;42225 -1;46467 -1;46607 -1;46687 -1;43095 -1;46866 -1;46934 -1;47022 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13885 B15936.89;26219 B15936.138;29420 B15936.92;31813 B15936.123;34205 B15936.93;29952 B15936.139;35966 B15936.96;39834 B15936.125;40211 B15936.97;37128 B15936.140;39613 B15936.100;40054 B15936.127;40700 B15936.101;41501 B15936.141;44480 B15936.104;44608 B15936.129;44687 B15936.105;33675 B15936.142;41268 B15936.108;45175 B15936.131;45464 B15936.109;36424 B15936.143;42402 B15936.112;45738 B15936.133;46264 B15936.113;42225 B15936.158;46467 B15936.116;46607 B15936.135;46687 B15936.117;43095 B15936.145;46866 B15936.120;46934 B15936.137;47022 B15936.121"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-194497) 16777216, degreeTerms% "13881 1;13884 -1;26265 -1;29435 -1;31840 -1;34219 -1;29952 -1;35966 -1;39834 -1;40211 -1;37186 -1;39639 -1;40072 -1;40722 -1;41501 -1;44480 -1;44608 -1;44687 -1;33731 -1;41324 -1;45230 -1;45479 -1;36424 -1;42402 -1;45738 -1;46264 -1;42266 -1;46482 -1;46621 -1;46701 -1;43095 -1;46866 -1;46934 -1;47022 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13884 B15936.89;26265 B15936.146;29435 B15936.94;31840 B15936.124;34219 B15936.95;29952 B15936.139;35966 B15936.96;39834 B15936.125;40211 B15936.97;37186 B15936.147;39639 B15936.102;40072 B15936.128;40722 B15936.103;41501 B15936.141;44480 B15936.104;44608 B15936.129;44687 B15936.105;33731 B15936.148;41324 B15936.110;45230 B15936.132;45479 B15936.111;36424 B15936.143;42402 B15936.112;45738 B15936.133;46264 B15936.113;42266 B15936.149;46482 B15936.118;46621 B15936.136;46701 B15936.119;43095 B15936.145;46866 B15936.120;46934 B15936.137;47022 B15936.121"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-752245) 33554432, degreeTerms% "13881 1;13883 -1;30335 -1;31554 -1;31921 -1;34478 -1;37128 -1;39613 -1;40054 -1;40700 -1;37186 -1;39639 -1;40072 -1;40722 -1;41501 -1;44480 -1;44608 -1;44687 -1;39921 -1;45647 -1;45790 -1;45914 -1;42225 -1;46467 -1;46607 -1;46687 -1;42266 -1;46482 -1;46621 -1;46701 -1;43095 -1;46866 -1;46934 -1;47022 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13883 B15936.89;30335 B15936.150;31554 B15936.98;31921 B15936.126;34478 B15936.99;37128 B15936.140;39613 B15936.100;40054 B15936.127;40700 B15936.101;37186 B15936.147;39639 B15936.102;40072 B15936.128;40722 B15936.103;41501 B15936.141;44480 B15936.104;44608 B15936.129;44687 B15936.105;39921 B15936.151;45647 B15936.114;45790 B15936.165;45914 B15936.115;42225 B15936.158;46467 B15936.116;46607 B15936.135;46687 B15936.117;42266 B15936.149;46482 B15936.118;46621 B15936.136;46701 B15936.119;43095 B15936.145;46866 B15936.120;46934 B15936.137;47022 B15936.121"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13881 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-170025) 16777216, degreeTerms% "13881 1;13882 -1;31002 -1;38412 -1;43963 -1;44984 -1;33675 -1;41268 -1;45175 -1;45464 -1;33731 -1;41324 -1;45230 -1;45479 -1;36424 -1;42402 -1;45738 -1;46264 -1;39921 -1;45647 -1;45790 -1;45914 -1;42225 -1;46467 -1;46607 -1;46687 -1;42266 -1;46482 -1;46621 -1;46701 -1;43095 -1;46866 -1;46934 -1;47022 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13882 B15936.89;31002 B15936.152;38412 B15936.106;43963 B15936.130;44984 B15936.107;33675 B15936.142;41268 B15936.108;45175 B15936.131;45464 B15936.109;33731 B15936.148;41324 B15936.110;45230 B15936.132;45479 B15936.111;36424 B15936.143;42402 B15936.112;45738 B15936.133;46264 B15936.113;39921 B15936.151;45647 B15936.114;45790 B15936.165;45914 B15936.115;42225 B15936.158;46467 B15936.116;46607 B15936.135;46687 B15936.117;42266 B15936.149;46482 B15936.118;46621 B15936.136;46701 B15936.119;43095 B15936.145;46866 B15936.120;46934 B15936.137;47022 B15936.121"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1268825) 67108864, degreeTerms% "13888 1;13894 -1;23086 -1;24025 -1;29424 -1;34207 -1;29431 -1;34217 -1;35968 -1;40213 -1;31555 -1;34479 -1;39616 -1;40702 -1;39636 -1;40719 -1;44481 -1;44689 -1;38414 -1;44985 -1;41274 -1;45466 -1;41311 -1;45477 -1;42406 -1;46267 -1;45648 -1;45915 -1;46469 -1;46688 -1;46481 -1;46700 -1;46869 -1;47023 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13894 B15936.89;23086 B15936.90;24025 B15936.91;29424 B15936.92;34207 B15936.93;29431 B15936.94;34217 B15936.95;35968 B15936.96;40213 B15936.97;31555 B15936.98;34479 B15936.99;39616 B15936.100;40702 B15936.101;39636 B15936.102;40719 B15936.103;44481 B15936.104;44689 B15936.105;38414 B15936.106;44985 B15936.107;41274 B15936.108;45466 B15936.109;41311 B15936.110;45477 B15936.111;42406 B15936.112;46267 B15936.113;45648 B15936.114;45915 B15936.115;46469 B15936.116;46688 B15936.117;46481 B15936.118;46700 B15936.119;46869 B15936.120;47023 B15936.121"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1549559) 67108864, degreeTerms% "13888 1;13893 -1;23358 -1;24025 -1;31818 -1;34207 -1;31828 -1;34217 -1;39836 -1;40213 -1;31922 -1;34479 -1;40057 -1;40702 -1;40069 -1;40719 -1;44610 -1;44689 -1;43964 -1;44985 -1;45180 -1;45466 -1;45218 -1;45477 -1;45741 -1;46267 -1;45791 -1;45915 -1;46608 -1;46688 -1;46620 -1;46700 -1;46935 -1;47023 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13893 B15936.89;23358 B15936.122;24025 B15936.91;31818 B15936.123;34207 B15936.93;31828 B15936.124;34217 B15936.95;39836 B15936.125;40213 B15936.97;31922 B15936.126;34479 B15936.99;40057 B15936.127;40702 B15936.101;40069 B15936.128;40719 B15936.103;44610 B15936.129;44689 B15936.105;43964 B15936.130;44985 B15936.107;45180 B15936.131;45466 B15936.109;45218 B15936.132;45477 B15936.111;45741 B15936.133;46267 B15936.113;45791 B15936.166;45915 B15936.115;46608 B15936.135;46688 B15936.117;46620 B15936.136;46700 B15936.119;46935 B15936.137;47023 B15936.121"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-283983) 16777216, degreeTerms% "13888 1;13892 -1;26225 -1;29424 -1;31818 -1;34207 -1;29956 -1;35968 -1;39836 -1;40213 -1;37144 -1;39616 -1;40057 -1;40702 -1;41505 -1;44481 -1;44610 -1;44689 -1;33682 -1;41274 -1;45180 -1;45466 -1;36427 -1;42406 -1;45741 -1;46267 -1;42240 -1;46469 -1;46608 -1;46688 -1;43098 -1;46869 -1;46935 -1;47023 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13892 B15936.89;26225 B15936.138;29424 B15936.92;31818 B15936.123;34207 B15936.93;29956 B15936.139;35968 B15936.96;39836 B15936.125;40213 B15936.97;37144 B15936.140;39616 B15936.100;40057 B15936.127;40702 B15936.101;41505 B15936.167;44481 B15936.104;44610 B15936.129;44689 B15936.105;33682 B15936.142;41274 B15936.108;45180 B15936.131;45466 B15936.109;36427 B15936.143;42406 B15936.112;45741 B15936.133;46267 B15936.113;42240 B15936.144;46469 B15936.116;46608 B15936.135;46688 B15936.117;43098 B15936.168;46869 B15936.120;46935 B15936.137;47023 B15936.121"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-731471) 67108864, degreeTerms% "13888 1;13891 -1;26248 -1;29431 -1;31828 -1;34217 -1;29956 -1;35968 -1;39836 -1;40213 -1;37135 -1;39636 -1;40069 -1;40719 -1;41505 -1;44481 -1;44610 -1;44689 -1;33691 -1;41311 -1;45218 -1;45477 -1;36427 -1;42406 -1;45741 -1;46267 -1;42234 -1;46481 -1;46620 -1;46700 -1;43098 -1;46869 -1;46935 -1;47023 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13891 B15936.89;26248 B15936.146;29431 B15936.94;31828 B15936.124;34217 B15936.95;29956 B15936.139;35968 B15936.96;39836 B15936.125;40213 B15936.97;37135 B15936.147;39636 B15936.102;40069 B15936.128;40719 B15936.103;41505 B15936.167;44481 B15936.104;44610 B15936.129;44689 B15936.105;33691 B15936.148;41311 B15936.110;45218 B15936.132;45477 B15936.111;36427 B15936.143;42406 B15936.112;45741 B15936.133;46267 B15936.113;42234 B15936.162;46481 B15936.118;46620 B15936.136;46700 B15936.119;43098 B15936.168;46869 B15936.120;46935 B15936.137;47023 B15936.121"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-890643) 67108864, degreeTerms% "13888 1;13890 -1;30336 -1;31555 -1;31922 -1;34479 -1;37144 -1;39616 -1;40057 -1;40702 -1;37135 -1;39636 -1;40069 -1;40719 -1;41505 -1;44481 -1;44610 -1;44689 -1;39923 -1;45648 -1;45791 -1;45915 -1;42240 -1;46469 -1;46608 -1;46688 -1;42234 -1;46481 -1;46620 -1;46700 -1;43098 -1;46869 -1;46935 -1;47023 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13890 B15936.89;30336 B15936.169;31555 B15936.98;31922 B15936.126;34479 B15936.99;37144 B15936.140;39616 B15936.100;40057 B15936.127;40702 B15936.101;37135 B15936.147;39636 B15936.102;40069 B15936.128;40719 B15936.103;41505 B15936.167;44481 B15936.104;44610 B15936.129;44689 B15936.105;39923 B15936.170;45648 B15936.114;45791 B15936.166;45915 B15936.115;42240 B15936.144;46469 B15936.116;46608 B15936.135;46688 B15936.117;42234 B15936.162;46481 B15936.118;46620 B15936.136;46700 B15936.119;43098 B15936.168;46869 B15936.120;46935 B15936.137;47023 B15936.121"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13888 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1629235) 67108864, degreeTerms% "13888 1;13889 -1;31005 -1;38414 -1;43964 -1;44985 -1;33682 -1;41274 -1;45180 -1;45466 -1;33691 -1;41311 -1;45218 -1;45477 -1;36427 -1;42406 -1;45741 -1;46267 -1;39923 -1;45648 -1;45791 -1;45915 -1;42240 -1;46469 -1;46608 -1;46688 -1;42234 -1;46481 -1;46620 -1;46700 -1;43098 -1;46869 -1;46935 -1;47023 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13889 B15936.89;31005 B15936.152;38414 B15936.106;43964 B15936.130;44985 B15936.107;33682 B15936.142;41274 B15936.108;45180 B15936.131;45466 B15936.109;33691 B15936.148;41311 B15936.110;45218 B15936.132;45477 B15936.111;36427 B15936.143;42406 B15936.112;45741 B15936.133;46267 B15936.113;39923 B15936.170;45648 B15936.114;45791 B15936.166;45915 B15936.115;42240 B15936.144;46469 B15936.116;46608 B15936.135;46688 B15936.117;42234 B15936.162;46481 B15936.118;46620 B15936.136;46700 B15936.119;43098 B15936.168;46869 B15936.120;46935 B15936.137;47023 B15936.121"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-362339) 67108864, degreeTerms% "13895 1;13900 -1;23087 -1;24026 -1;29436 -2;34220 -2;35976 -1;40223 -1;31541 -1;34460 -1;39618 -2;40703 -2;44483 -1;44690 -1;38415 -1;44986 -1;41340 -2;45506 -2;42448 -1;46290 -1;45625 -1;45895 -1;46483 -2;46702 -2;46872 -1;47024 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13900 B15936.89;23087 B15936.90;24026 B15936.91;29436 B15936.92;34220 B15936.93;29436 B15936.94;34220 B15936.95;35976 B15936.96;40223 B15936.97;31541 B15936.98;34460 B15936.99;39618 B15936.100;40703 B15936.101;39618 B15936.102;40703 B15936.103;44483 B15936.104;44690 B15936.105;38415 B15936.106;44986 B15936.107;41340 B15936.108;45506 B15936.109;41340 B15936.110;45506 B15936.111;42448 B15936.112;46290 B15936.113;45625 B15936.114;45895 B15936.115;46483 B15936.153;46702 B15936.117;46483 B15936.118;46702 B15936.119;46872 B15936.154;47024 B15936.121"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13895 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1059647) 67108864, degreeTerms% "13895 1;13899 -1;23359 -1;24026 -1;31841 -2;34220 -2;39837 -1;40223 -1;31914 -1;34460 -1;40059 -2;40703 -2;44612 -1;44690 -1;43965 -1;44986 -1;45241 -2;45506 -2;45767 -1;46290 -1;45774 -1;45895 -1;46609 -2;46702 -2;46936 -1;47024 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13899 B15936.89;23359 B15936.122;24026 B15936.91;31841 B15936.123;34220 B15936.93;31841 B15936.124;34220 B15936.95;39837 B15936.125;40223 B15936.97;31914 B15936.126;34460 B15936.99;40059 B15936.127;40703 B15936.101;40059 B15936.128;40703 B15936.103;44612 B15936.129;44690 B15936.105;43965 B15936.130;44986 B15936.107;45241 B15936.131;45506 B15936.109;45241 B15936.132;45506 B15936.111;45767 B15936.133;46290 B15936.113;45774 B15936.165;45895 B15936.115;46609 B15936.135;46702 B15936.117;46609 B15936.157;46702 B15936.119;46936 B15936.137;47024 B15936.121"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16112
end
