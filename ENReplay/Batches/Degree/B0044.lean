module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.P006
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2915421) 67108864, degreeTerms% "01300 1;01303 -1;04220 -1;04328 -1;06219 -2;06673 -2;09097 -1;09227 -1;07605 -1;07792 -1;10285 -2;10485 -2;11206 -1;11431 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01303 P002.0708;04220 P002.0727;04328 P002.0712;06219 P002.0728;06673 P002.0714;06219 P002.0729;06673 P002.0716;09097 P005.1853;09227 P002.0718;07605 P002.0731;07792 P002.0720;10285 P002.0744;10485 P002.0722;10285 P002.0733;10485 P002.0724;11206 P002.0734;11431 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (70899) 2097152, degreeTerms% "01300 1;01302 -1;04998 -1;05501 -1;06219 -1;06673 -1;07421 -1;08346 -1;09097 -1;09227 -1;09751 -1;09866 -1;10285 -1;10485 -1;10936 -1;11005 -1;11206 -1;11431 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01302 P002.0745;04998 P002.0735;05501 P002.0713;06219 P002.0728;06673 P002.0714;07421 P005.1854;08346 P002.0717;09097 P005.1853;09227 P002.0718;09751 P002.0746;09866 P002.0721;10285 P002.0744;10485 P002.0722;10936 P002.0747;11005 P002.0725;11206 P002.0734;11431 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (70899) 2097152, degreeTerms% "01300 1;01302 -1;04998 -1;05501 -1;06219 -1;06673 -1;07421 -1;08346 -1;09097 -1;09227 -1;09751 -1;09866 -1;10285 -1;10485 -1;10936 -1;11005 -1;11206 -1;11431 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2632903) 67108864, degreeTerms% "01300 1;01301 -1;07048 -1;07255 -1;07605 -1;07792 -1;09751 -2;09866 -2;10285 -2;10485 -2;10936 -1;11005 -1;11206 -1;11431 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01301 P002.0708;07048 P002.0741;07255 P002.0719;07605 P002.0731;07792 P002.0720;09751 P002.0746;09866 P002.0721;10285 P002.0744;10485 P002.0722;09751 P002.0740;09866 P002.0723;10285 P002.0733;10485 P002.0724;10936 P002.0747;11005 P002.0725;11206 P002.0734;11431 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4530979) 67108864, degreeTerms% "04216 1;04221 -1;16033 -1;16090 -1;16935 -2;17238 -2;18866 -1;19343 -1;17118 -1;17329 -1;19108 -2;19616 -2;20831 -1;20962 -1;17293 -1;17349 -1;19537 -2;19647 -2;20946 -1;20992 -1;20149 -1;20429 -1;21107 -2;21156 -2;21217 -1;21251 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04221 P005.1855;16033 P005.1856;16090 P005.1857;16935 P005.1858;17238 P005.1859;16935 P005.1860;17238 P005.1861;18866 P005.1862;19343 P005.1863;17118 P005.1864;17329 P005.1865;19108 P005.1866;19616 P005.1867;19108 P005.1868;19616 P005.1869;20831 P005.1870;20962 P005.1871;17293 P005.1872;17349 P005.1873;19537 P005.1874;19647 P005.1875;19537 P005.1876;19647 P005.1877;20946 P005.1878;20992 P005.1879;20149 P005.1880;20429 P005.1881;21107 P005.1882;21156 P005.1883;21107 P005.1884;21156 P005.1885;21217 P005.1886;21251 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5639587) 67108864, degreeTerms% "04216 1;04220 -1;16043 -1;16090 -1;16960 -2;17238 -2;18878 -1;19343 -1;17278 -1;17329 -1;19506 -2;19616 -2;20932 -1;20962 -1;17132 -1;17349 -1;19130 -2;19647 -2;20854 -1;20992 -1;20160 -1;20429 -1;21128 -2;21156 -2;21226 -1;21251 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04220 P005.1855;16043 P005.1888;16090 P005.1857;16960 P005.1889;17238 P005.1859;16960 P005.1890;17238 P005.1861;18878 P005.1891;19343 P005.1863;17278 P005.1892;17329 P005.1865;19506 P005.1893;19616 P005.1867;19506 P005.1894;19616 P005.1869;20932 P005.1895;20962 P005.1871;17132 P005.1896;17349 P005.1873;19130 P005.1897;19647 P005.1875;19130 P005.1898;19647 P005.1877;20854 P005.1899;20992 P005.1879;20160 P005.1900;20429 P005.1881;21128 P005.1919;21156 P005.1883;21128 P005.1902;21156 P005.1885;21226 P005.1903;21251 P005.1887"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4293097) 67108864, degreeTerms% "04216 1;04219 -1;16860 -1;16935 -1;16960 -1;17238 -1;18830 -1;18866 -1;18878 -1;19343 -1;19018 -1;19108 -1;19506 -1;19616 -1;20807 -1;20831 -1;20932 -1;20962 -1;19040 -1;19537 -1;19130 -1;19647 -1;20816 -1;20946 -1;20854 -1;20992 -1;21091 -1;21107 -1;21128 -1;21156 -1;21180 -1;21217 -1;21226 -1;21251 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04219 P006.1920;16860 P005.1904;16935 P005.1858;16960 P005.1889;17238 P005.1859;18830 P005.1905;18866 P005.1862;18878 P005.1891;19343 P005.1863;19018 P005.1906;19108 P005.1866;19506 P005.1893;19616 P005.1867;20807 P005.1907;20831 P005.1870;20932 P005.1895;20962 P005.1871;19040 P005.1908;19537 P005.1874;19130 P005.1897;19647 P005.1875;20816 P005.1909;20946 P005.1878;20854 P005.1899;20992 P005.1879;21091 P006.1921;21107 P005.1882;21128 P005.1919;21156 P005.1883;21180 P005.1911;21217 P005.1886;21226 P005.1903;21251 P005.1887"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4293097) 67108864, degreeTerms% "04216 1;04219 -1;16860 -1;16935 -1;16960 -1;17238 -1;18830 -1;18866 -1;18878 -1;19343 -1;19018 -1;19108 -1;19506 -1;19616 -1;20807 -1;20831 -1;20932 -1;20962 -1;19040 -1;19537 -1;19130 -1;19647 -1;20816 -1;20946 -1;20854 -1;20992 -1;21091 -1;21107 -1;21128 -1;21156 -1;21180 -1;21217 -1;21226 -1;21251 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (580587) 16777216, degreeTerms% "04216 1;04218 -1;17015 -1;17118 -1;17278 -1;17329 -1;19018 -2;19108 -2;19506 -2;19616 -2;20807 -1;20831 -1;20932 -1;20962 -1;20110 -1;20149 -1;20160 -1;20429 -1;21091 -2;21107 -2;21128 -2;21156 -2;21180 -1;21217 -1;21226 -1;21251 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04218 P005.1855;17015 P005.1916;17118 P005.1864;17278 P005.1892;17329 P005.1865;19018 P005.1906;19108 P005.1866;19506 P005.1893;19616 P005.1867;19018 P005.1913;19108 P005.1868;19506 P005.1894;19616 P005.1869;20807 P005.1907;20831 P005.1870;20932 P005.1895;20962 P005.1871;20110 P005.1917;20149 P005.1880;20160 P005.1900;20429 P005.1881;21091 P006.1921;21107 P005.1882;21128 P005.1919;21156 P005.1883;21091 P005.1915;21107 P005.1884;21128 P005.1902;21156 P005.1885;21180 P005.1911;21217 P005.1886;21226 P005.1903;21251 P005.1887"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04216 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (933591) 16777216, degreeTerms% "04216 1;04217 -1;17029 -1;17293 -1;17132 -1;17349 -1;19040 -2;19537 -2;19130 -2;19647 -2;20816 -1;20946 -1;20854 -1;20992 -1;20110 -1;20149 -1;20160 -1;20429 -1;21091 -2;21107 -2;21128 -2;21156 -2;21180 -1;21217 -1;21226 -1;21251 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04217 P005.1855;17029 P005.1918;17293 P005.1872;17132 P005.1896;17349 P005.1873;19040 P005.1908;19537 P005.1874;19130 P005.1897;19647 P005.1875;19040 P005.1914;19537 P005.1876;19130 P005.1898;19647 P005.1877;20816 P005.1909;20946 P005.1878;20854 P005.1899;20992 P005.1879;20110 P005.1917;20149 P005.1880;20160 P005.1900;20429 P005.1881;21091 P006.1921;21107 P005.1882;21128 P005.1919;21156 P005.1883;21091 P005.1915;21107 P005.1884;21128 P005.1902;21156 P005.1885;21180 P005.1911;21217 P005.1886;21226 P005.1903;21251 P005.1887"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (6386729) 67108864, degreeTerms% "01319 1;01328 -1;04084 -1;04334 -1;05515 -1;06680 -1;05557 -1;06720 -1;08359 -1;09234 -1;07231 -1;07760 -1;09873 -1;10492 -1;09915 -1;10541 -1;11012 -1;11438 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01328 P002.0708;04084 P002.0711;04334 P002.0712;05515 P002.0713;06680 P002.0714;05557 P002.0715;06720 P002.0716;08359 P002.0717;09234 P002.0718;07231 P002.0719;07760 P002.0720;09873 P002.0721;10492 P002.0722;09915 P002.0723;10541 P002.0724;11012 P002.0725;11438 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7869287) 67108864, degreeTerms% "01319 1;01323 -1;04227 -1;04334 -1;06226 -1;06680 -1;06268 -1;06720 -1;09103 -1;09234 -1;07575 -1;07760 -1;10286 -1;10492 -1;10317 -1;10541 -1;11213 -1;11438 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01323 P002.0708;04227 P002.0727;04334 P002.0712;06226 P002.0728;06680 P002.0714;06268 P002.0729;06720 P002.0716;09103 P005.1853;09234 P002.0718;07575 P002.0731;07760 P002.0720;10286 P002.0732;10492 P002.0722;10317 P002.0733;10541 P002.0724;11213 P002.0734;11438 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (989235) 67108864, degreeTerms% "01319 1;01322 -1;05005 -1;05515 -1;06226 -1;06680 -1;07433 -1;08359 -1;09103 -1;09234 -1;09752 -1;09873 -1;10286 -1;10492 -1;10943 -1;11012 -1;11213 -1;11438 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01322 P002.0708;05005 P002.0735;05515 P002.0713;06226 P002.0728;06680 P002.0714;07433 P005.1854;08359 P002.0717;09103 P005.1853;09234 P002.0718;09752 P002.0749;09873 P002.0721;10286 P002.0732;10492 P002.0722;10943 P002.0747;11012 P002.0725;11213 P002.0734;11438 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (827227) 33554432, degreeTerms% "01319 1;01321 -1;05023 -1;05557 -1;06268 -1;06720 -1;07433 -1;08359 -1;09103 -1;09234 -1;09768 -1;09915 -1;10317 -1;10541 -1;10943 -1;11012 -1;11213 -1;11438 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01321 P002.0708;05023 P002.0739;05557 P002.0715;06268 P002.0729;06720 P002.0716;07433 P005.1854;08359 P002.0717;09103 P005.1853;09234 P002.0718;09768 P002.0740;09915 P002.0723;10317 P002.0733;10541 P002.0724;10943 P002.0747;11012 P002.0725;11213 P002.0734;11438 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01319 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1653223) 16777216, degreeTerms% "01319 1;01320 -1;07022 -1;07231 -1;07575 -1;07760 -1;09752 -1;09873 -1;10286 -1;10492 -1;09768 -1;09915 -1;10317 -1;10541 -1;10943 -1;11012 -1;11213 -1;11438 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01320 P002.0708;07022 P002.0741;07231 P002.0719;07575 P002.0731;07760 P002.0720;09752 P002.0749;09873 P002.0721;10286 P002.0732;10492 P002.0722;09768 P002.0740;09915 P002.0723;10317 P002.0733;10541 P002.0724;10943 P002.0747;11012 P002.0725;11213 P002.0734;11438 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5688775) 33554432, degreeTerms% "04222 1;04228 -1;16034 -1;16091 -1;16936 -1;17239 -1;16949 -1;17246 -1;18867 -1;19344 -1;17119 -1;17330 -1;19109 -1;19617 -1;19116 -1;19625 -1;20832 -1;20963 -1;17290 -1;17346 -1;19536 -1;19646 -1;19541 -1;19651 -1;20947 -1;20993 -1;20143 -1;20423 -1;21108 -1;21157 -1;21116 -1;21162 -1;21218 -1;21252 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04228 P005.1855;16034 P005.1856;16091 P005.1857;16936 P005.1858;17239 P005.1859;16949 P005.1860;17246 P005.1861;18867 P005.1862;19344 P005.1863;17119 P005.1864;17330 P005.1865;19109 P005.1866;19617 P005.1867;19116 P005.1868;19625 P005.1869;20832 P005.1870;20963 P005.1871;17290 P005.1872;17346 P005.1873;19536 P005.1874;19646 P005.1875;19541 P005.1876;19651 P005.1877;20947 P005.1878;20993 P005.1879;20143 P005.1880;20423 P005.1881;21108 P005.1882;21157 P005.1883;21116 P005.1884;21162 P005.1885;21218 P005.1886;21252 P005.1887"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (612245) 67108864, degreeTerms% "04222 1;04227 -1;16044 -1;16091 -1;16961 -1;17239 -1;16964 -1;17246 -1;18879 -1;19344 -1;17279 -1;17330 -1;19507 -1;19617 -1;19515 -1;19625 -1;20933 -1;20963 -1;17129 -1;17346 -1;19129 -1;19646 -1;19134 -1;19651 -1;20855 -1;20993 -1;20156 -1;20423 -1;21128 -1;21157 -1;21130 -1;21162 -1;21227 -1;21252 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04227 P005.1855;16044 P005.1888;16091 P005.1857;16961 P005.1889;17239 P005.1859;16964 P005.1890;17246 P005.1861;18879 P005.1891;19344 P005.1863;17279 P005.1892;17330 P005.1865;19507 P005.1893;19617 P005.1867;19515 P005.1894;19625 P005.1869;20933 P005.1895;20963 P005.1871;17129 P005.1896;17346 P005.1873;19129 P005.1897;19646 P005.1875;19134 P005.1898;19651 P005.1877;20855 P005.1899;20993 P005.1879;20156 P005.1900;20423 P005.1881;21128 P005.1901;21157 P005.1883;21130 P006.1922;21162 P005.1885;21227 P005.1903;21252 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-10182751) 67108864, degreeTerms% "04222 1;04226 -1;16861 -1;16936 -1;16961 -1;17239 -1;18831 -1;18867 -1;18879 -1;19344 -1;19019 -1;19109 -1;19507 -1;19617 -1;20808 -1;20832 -1;20933 -1;20963 -1;19039 -1;19536 -1;19129 -1;19646 -1;20817 -1;20947 -1;20855 -1;20993 -1;21091 -1;21108 -1;21128 -1;21157 -1;21181 -1;21218 -1;21227 -1;21252 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04226 P005.1855;16861 P005.1904;16936 P005.1858;16961 P005.1889;17239 P005.1859;18831 P005.1905;18867 P005.1862;18879 P005.1891;19344 P005.1863;19019 P005.1906;19109 P005.1866;19507 P005.1893;19617 P005.1867;20808 P005.1907;20832 P005.1870;20933 P005.1895;20963 P005.1871;19039 P005.1908;19536 P005.1874;19129 P005.1897;19646 P005.1875;20817 P005.1909;20947 P005.1878;20855 P005.1899;20993 P005.1879;21091 P005.1910;21108 P005.1882;21128 P005.1901;21157 P005.1883;21181 P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1339727) 8388608, degreeTerms% "04222 1;04225 -1;16867 -1;16949 -1;16964 -1;17246 -1;18831 -1;18867 -1;18879 -1;19344 -1;19026 -1;19116 -1;19515 -1;19625 -1;20808 -1;20832 -1;20933 -1;20963 -1;19044 -1;19541 -1;19134 -1;19651 -1;20817 -1;20947 -1;20855 -1;20993 -1;21096 -1;21116 -1;21130 -1;21162 -1;21181 -1;21218 -1;21227 -1;21252 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04225 P005.1855;16867 P005.1912;16949 P005.1860;16964 P005.1890;17246 P005.1861;18831 P005.1905;18867 P005.1862;18879 P005.1891;19344 P005.1863;19026 P005.1913;19116 P005.1868;19515 P005.1894;19625 P005.1869;20808 P005.1907;20832 P005.1870;20933 P005.1895;20963 P005.1871;19044 P005.1914;19541 P005.1876;19134 P005.1898;19651 P005.1877;20817 P005.1909;20947 P005.1878;20855 P005.1899;20993 P005.1879;21096 P006.1923;21116 P005.1884;21130 P006.1922;21162 P005.1885;21181 P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (6749623) 33554432, degreeTerms% "04222 1;04224 -1;17016 -1;17119 -1;17279 -1;17330 -1;19019 -1;19109 -1;19507 -1;19617 -1;19026 -1;19116 -1;19515 -1;19625 -1;20808 -1;20832 -1;20933 -1;20963 -1;20104 -1;20143 -1;20156 -1;20423 -1;21091 -1;21108 -1;21128 -1;21157 -1;21096 -1;21116 -1;21130 -1;21162 -1;21181 -1;21218 -1;21227 -1;21252 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04224 P005.1855;17016 P005.1916;17119 P005.1864;17279 P005.1892;17330 P005.1865;19019 P005.1906;19109 P005.1866;19507 P005.1893;19617 P005.1867;19026 P005.1913;19116 P005.1868;19515 P005.1894;19625 P005.1869;20808 P005.1907;20832 P005.1870;20933 P005.1895;20963 P005.1871;20104 P005.1917;20143 P005.1880;20156 P005.1900;20423 P005.1881;21091 P005.1910;21108 P005.1882;21128 P005.1901;21157 P005.1883;21096 P006.1923;21116 P005.1884;21130 P006.1922;21162 P005.1885;21181 P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04222 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1603425) 33554432, degreeTerms% "04222 1;04223 -1;17026 -1;17290 -1;17129 -1;17346 -1;19039 -1;19536 -1;19129 -1;19646 -1;19044 -1;19541 -1;19134 -1;19651 -1;20817 -1;20947 -1;20855 -1;20993 -1;20104 -1;20143 -1;20156 -1;20423 -1;21091 -1;21108 -1;21128 -1;21157 -1;21096 -1;21116 -1;21130 -1;21162 -1;21181 -1;21218 -1;21227 -1;21252 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04223 P005.1855;17026 P005.1918;17290 P005.1872;17129 P005.1896;17346 P005.1873;19039 P005.1908;19536 P005.1874;19129 P005.1897;19646 P005.1875;19044 P005.1914;19541 P005.1876;19134 P005.1898;19651 P005.1877;20817 P005.1909;20947 P005.1878;20855 P005.1899;20993 P005.1879;20104 P005.1917;20143 P005.1880;20156 P005.1900;20423 P005.1881;21091 P005.1910;21108 P005.1882;21128 P005.1901;21157 P005.1883;21096 P006.1923;21116 P005.1884;21130 P006.1922;21162 P005.1885;21181 P005.1911;21218 P005.1886;21227 P005.1903;21252 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1856877) 67108864, degreeTerms% "00493 1;00494 -1;01349 -1;01737 -1;02577 -1;03162 -1;02714 -1;03245 -1;03133 -1;03619 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00494 P002.0743;01349 P002.0696;02577 P002.0697;02714 P002.0698;03133 P002.0699;01737 P002.0700;03162 P002.0701;03245 P002.0702;03619 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (1856877) 67108864, degreeTerms% "00493 1;00494 -1;01349 -1;01737 -1;02577 -1;03162 -1;02714 -1;03245 -1;03133 -1;03619 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-9227283) 67108864, degreeTerms% "00493 1;00505 -1;01299 -1;02577 -2;03162 -1;01716 -1;03133 -2;03619 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00505 P002.0695;01299 P002.0708;01716 P002.0709;02577 P002.0697;03133 P002.0699;02577 P002.0705;03133 P002.0707;03162 P002.0701;03619 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00493 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-898747) 16777216, degreeTerms% "00493 1;00498 -1;01436 -1;02714 -2;03245 -1;01716 -1;03133 -2;03619 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00498 P002.0695;01436 P002.0710;01716 P002.0709;02714 P002.0698;03133 P002.0699;02714 P002.0742;03133 P002.0707;03245 P002.0702;03619 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-8873721) 67108864, degreeTerms% "01340 1;01344 -1;04233 -1;04340 -1;06233 -1;06687 -1;06289 -1;06733 -1;09116 -1;09262 -1;07611 -1;07806 -1;10298 -1;10520 -1;10351 -1;10576 -1;11220 -1;11445 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01344 P002.0708;04233 P002.0727;04340 P002.0712;06233 P002.0728;06687 P002.0714;06289 P002.0729;06733 P002.0716;09116 P002.0730;09262 P002.0718;07611 P002.0731;07806 P002.0720;10298 P002.0732;10520 P002.0722;10351 P002.0733;10576 P002.0724;11220 P002.0734;11445 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1456851) 67108864, degreeTerms% "01340 1;01349 -1;04090 -1;04340 -1;05522 -1;06687 -1;05578 -1;06733 -1;08373 -1;09262 -1;07261 -1;07806 -1;09894 -1;10520 -1;09943 -1;10576 -1;11037 -1;11445 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01349 P002.0708;04090 P002.0711;04340 P002.0712;05522 P002.0713;06687 P002.0714;05578 P002.0715;06733 P002.0716;08373 P002.0717;09262 P002.0718;07261 P002.0719;07806 P002.0720;09894 P002.0721;10520 P002.0722;09943 P002.0723;10576 P002.0724;11037 P002.0725;11445 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1814339) 33554432, degreeTerms% "01340 1;01343 -1;04997 -1;06233 -1;05522 -1;06687 -1;07415 -1;09116 -1;08373 -1;09262 -1;09749 -1;10298 -1;09894 -1;10520 -1;10940 -1;11220 -1;11037 -1;11445 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01343 P002.0708;04997 P002.0751;05522 P002.0713;06233 P002.0728;06687 P002.0714;07415 P002.0736;08373 P002.0717;09116 P002.0730;09262 P002.0718;09749 P002.0737;09894 P002.0721;10298 P002.0732;10520 P002.0722;10940 P002.0738;11037 P002.0725;11220 P002.0734;11445 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3100527) 33554432, degreeTerms% "01340 1;01342 -1;05041 -1;06289 -1;05578 -1;06733 -1;07415 -1;09116 -1;08373 -1;09262 -1;09789 -1;10351 -1;09943 -1;10576 -1;10940 -1;11220 -1;11037 -1;11445 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01342 P002.0708;05041 P002.0739;05578 P002.0715;06289 P002.0729;06733 P002.0716;07415 P002.0736;08373 P002.0717;09116 P002.0730;09262 P002.0718;09789 P002.0740;09943 P002.0723;10351 P002.0733;10576 P002.0724;10940 P002.0738;11037 P002.0725;11220 P002.0734;11445 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01340 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-838851) 67108864, degreeTerms% "01340 1;01341 -1;07055 -1;07611 -1;07261 -1;07806 -1;09749 -1;10298 -1;09894 -1;10520 -1;09789 -1;10351 -1;09943 -1;10576 -1;10940 -1;11220 -1;11037 -1;11445 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01341 P002.0708;07055 P002.0741;07261 P002.0719;07611 P002.0731;07806 P002.0720;09749 P002.0737;09894 P002.0721;10298 P002.0732;10520 P002.0722;09789 P002.0740;09943 P002.0723;10351 P002.0733;10576 P002.0724;10940 P002.0738;11037 P002.0725;11220 P002.0734;11445 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-962085) 33554432, degreeTerms% "04229 1;04233 -1;16035 -1;16092 -1;16937 -1;17240 -1;16951 -1;17247 -1;18868 -1;19345 -1;17121 -1;17333 -2;19110 -1;19619 -2;19119 -1;19629 -2;20836 -1;20968 -2;17281 -1;19509 -1;19519 -1;20935 -1;20151 -1;20430 -1;21112 -1;21158 -1;21121 -1;21163 -1;21219 -1;21253 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04233 P006.1924;16035 P005.1856;16092 P005.1857;16937 P005.1858;17240 P005.1859;16951 P005.1860;17247 P005.1861;18868 P005.1862;19345 P005.1863;17121 P005.1864;17333 P005.1865;19110 P005.1866;19619 P005.1867;19119 P005.1868;19629 P005.1869;20836 P005.1870;20968 P005.1871;17281 P005.1872;17333 P005.1873;19509 P005.1874;19619 P005.1875;19519 P005.1876;19629 P005.1877;20935 P005.1878;20968 P005.1879;20151 P005.1880;20430 P005.1881;21112 P005.1882;21158 P005.1883;21121 P005.1884;21163 P005.1885;21219 P005.1886;21253 P005.1887"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-962085) 33554432, degreeTerms% "04229 1;04233 -1;16035 -1;16092 -1;16937 -1;17240 -1;16951 -1;17247 -1;18868 -1;19345 -1;17281 -1;17333 -2;19509 -1;19619 -2;19519 -1;19629 -2;20935 -1;20968 -2;17121 -1;19110 -1;19119 -1;20836 -1;20151 -1;20430 -1;21112 -1;21158 -1;21121 -1;21163 -1;21219 -1;21253 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04233 P006.1924;16035 P005.1856;16092 P005.1857;16937 P005.1858;17240 P005.1859;16951 P005.1860;17247 P005.1861;18868 P005.1862;19345 P005.1863;17121 P005.1864;17333 P005.1865;19110 P005.1866;19619 P005.1867;19119 P005.1868;19629 P005.1869;20836 P005.1870;20968 P005.1871;17281 P005.1872;17333 P005.1873;19509 P005.1874;19619 P005.1875;19519 P005.1876;19629 P005.1877;20935 P005.1878;20968 P005.1879;20151 P005.1880;20430 P005.1881;21112 P005.1882;21158 P005.1883;21121 P005.1884;21163 P005.1885;21219 P005.1886;21253 P005.1887"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5011495) 33554432, degreeTerms% "04229 1;04232 -1;16862 -1;16937 -2;17240 -1;18832 -1;18868 -2;19345 -1;19020 -2;19110 -2;19509 -2;19619 -2;20809 -2;20836 -2;20935 -2;20968 -2;21092 -1;21112 -2;21158 -1;21182 -1;21219 -2;21253 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04232 P006.1924;16862 P005.1904;16937 P005.1858;16937 P005.1889;17240 P005.1859;18832 P005.1905;18868 P005.1862;18868 P005.1891;19345 P005.1863;19020 P005.1906;19110 P005.1866;19509 P005.1893;19619 P005.1867;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;19020 P005.1908;19509 P005.1874;19110 P005.1897;19619 P005.1875;20809 P005.1909;20935 P005.1878;20836 P005.1899;20968 P005.1879;21092 P005.1910;21112 P005.1882;21112 P005.1901;21158 P005.1883;21182 P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2435217) 33554432, degreeTerms% "04229 1;04231 -1;16868 -1;16951 -2;17247 -1;18832 -1;18868 -2;19345 -1;19029 -2;19119 -2;19519 -2;19629 -2;20809 -2;20836 -2;20935 -2;20968 -2;21099 -1;21121 -2;21163 -1;21182 -1;21219 -2;21253 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04231 P006.1924;16868 P005.1912;16951 P005.1860;16951 P005.1890;17247 P005.1861;18832 P005.1905;18868 P005.1862;18868 P005.1891;19345 P005.1863;19029 P005.1913;19119 P005.1868;19519 P005.1894;19629 P005.1869;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;19029 P005.1914;19519 P005.1876;19119 P005.1898;19629 P005.1877;20809 P005.1909;20935 P005.1878;20836 P005.1899;20968 P005.1879;21099 P005.1915;21121 P005.1884;21121 P006.1922;21163 P005.1885;21182 P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (3031985) 67108864, degreeTerms% "04229 1;04230 -1;17018 -1;17121 -1;17281 -1;17333 -1;19020 -1;19110 -1;19509 -1;19619 -1;19029 -1;19119 -1;19519 -1;19629 -1;20809 -1;20836 -1;20935 -1;20968 -1;20111 -1;20151 -2;20430 -1;21092 -1;21112 -2;21158 -1;21099 -1;21121 -2;21163 -1;21182 -1;21219 -2;21253 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04230 P006.1924;17018 P005.1916;17121 P005.1864;17281 P005.1892;17333 P005.1865;19020 P005.1906;19110 P005.1866;19509 P005.1893;19619 P005.1867;19029 P005.1913;19119 P005.1868;19519 P005.1894;19629 P005.1869;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;20111 P005.1917;20151 P005.1880;20151 P005.1900;20430 P005.1881;21092 P005.1910;21112 P005.1882;21112 P005.1901;21158 P005.1883;21099 P005.1915;21121 P005.1884;21121 P006.1922;21163 P005.1885;21182 P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04229 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3031985) 67108864, degreeTerms% "04229 1;04230 -1;17018 -1;17281 -1;17121 -1;17333 -1;19020 -1;19509 -1;19110 -1;19619 -1;19029 -1;19519 -1;19119 -1;19629 -1;20809 -1;20935 -1;20836 -1;20968 -1;20111 -1;20151 -2;20430 -1;21092 -1;21112 -2;21158 -1;21099 -1;21121 -2;21163 -1;21182 -1;21219 -2;21253 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04230 P006.1924;17018 P005.1916;17121 P005.1864;17281 P005.1892;17333 P005.1865;19020 P005.1906;19110 P005.1866;19509 P005.1893;19619 P005.1867;19029 P005.1913;19119 P005.1868;19519 P005.1894;19629 P005.1869;20809 P005.1907;20836 P005.1870;20935 P005.1895;20968 P005.1871;20111 P005.1917;20151 P005.1880;20151 P005.1900;20430 P005.1881;21092 P005.1910;21112 P005.1882;21112 P005.1901;21158 P005.1883;21099 P005.1915;21121 P005.1884;21121 P006.1922;21163 P005.1885;21182 P005.1911;21219 P005.1886;21219 P005.1903;21253 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-111717) 16777216, degreeTerms% "00517 1;00518 -1;01370 -1;01750 -1;02616 -1;03195 -2;02671 -1;03183 -1;03635 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00518 P002.0757;01370 P002.0696;02616 P002.0697;02671 P002.0755;03183 P002.0699;01750 P002.0700;03195 P002.0701;03195 P002.0754;03635 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-111717) 16777216, degreeTerms% "00517 1;00518 -1;01370 -1;01750 -1;02671 -1;03195 -2;02616 -1;03183 -1;03635 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00518 P002.0757;01370 P002.0696;02616 P002.0697;02671 P002.0755;03183 P002.0699;01750 P002.0700;03195 P002.0701;03195 P002.0754;03635 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1837137) 33554432, degreeTerms% "00517 1;00522 -1;01359 -1;02616 -1;02671 -1;03195 -1;01744 -1;03183 -2;03635 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00522 P002.0757;01359 P002.0708;01744 P002.0709;02616 P002.0697;03183 P002.0699;02671 P002.0705;03183 P002.0753;03195 P002.0701;03635 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00517 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1837137) 33554432, degreeTerms% "00517 1;00522 -1;01359 -1;02671 -1;02616 -1;03195 -1;01744 -1;03183 -2;03635 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00522 P002.0757;01359 P002.0708;01744 P002.0709;02616 P002.0697;03183 P002.0699;02671 P002.0705;03183 P002.0753;03195 P002.0701;03635 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6088333) 33554432, degreeTerms% "01361 1;01365 -1;04237 -1;04347 -1;06275 -1;06727 -1;06247 -1;06701 -1;09123 -1;09269 -1;07615 -1;07813 -1;10344 -1;10569 -1;10305 -1;10527 -1;11227 -1;11452 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01365 P002.0708;04237 P002.0727;04347 P002.0712;06247 P002.0728;06701 P002.0714;06275 P002.0729;06727 P002.0716;09123 P002.0730;09269 P002.0718;07615 P002.0731;07813 P002.0720;10305 P002.0732;10527 P002.0722;10344 P002.0733;10569 P002.0724;11227 P002.0734;11452 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-54685) 33554432, degreeTerms% "01361 1;01370 -1;04096 -1;04347 -1;05564 -1;06727 -1;05536 -1;06701 -1;08387 -1;09269 -1;07267 -1;07813 -1;09936 -1;10569 -1;09901 -1;10527 -1;11044 -1;11452 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01370 P002.0708;04096 P002.0711;04347 P002.0712;05536 P002.0713;06701 P002.0714;05564 P002.0715;06727 P002.0716;08387 P002.0717;09269 P002.0718;07267 P002.0719;07813 P002.0720;09901 P002.0721;10527 P002.0722;09936 P002.0723;10569 P002.0724;11044 P002.0725;11452 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (8206465) 67108864, degreeTerms% "01361 1;01363 -1;05028 -1;06275 -1;05564 -1;06727 -1;07427 -1;09123 -1;08387 -1;09269 -1;09783 -1;10344 -1;09936 -1;10569 -1;10950 -1;11227 -1;11044 -1;11452 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01363 P002.0708;05028 P005.1766;05564 P002.0715;06275 P002.0729;06727 P002.0716;07427 P002.0736;08387 P002.0717;09123 P002.0730;09269 P002.0718;09783 P002.0759;09936 P002.0723;10344 P002.0733;10569 P002.0724;10950 P002.0738;11044 P002.0725;11227 P002.0734;11452 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (3208925) 33554432, degreeTerms% "01361 1;01364 -1;05010 -1;06247 -1;05536 -1;06701 -1;07427 -1;09123 -1;08387 -1;09269 -1;09755 -1;10305 -1;09901 -1;10527 -1;10950 -1;11227 -1;11044 -1;11452 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01364 P002.0708;05010 P002.0751;05536 P002.0713;06247 P002.0728;06701 P002.0714;07427 P002.0736;08387 P002.0717;09123 P002.0730;09269 P002.0718;09755 P002.0758;09901 P002.0721;10305 P002.0732;10527 P002.0722;10950 P002.0738;11044 P002.0725;11227 P002.0734;11452 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01361 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1956841) 67108864, degreeTerms% "01361 1;01362 -1;07062 -1;07615 -1;07267 -1;07813 -1;09783 -1;10344 -1;09936 -1;10569 -1;09755 -1;10305 -1;09901 -1;10527 -1;10950 -1;11227 -1;11044 -1;11452 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01362 P002.0708;07062 P002.0741;07267 P002.0719;07615 P002.0731;07813 P002.0720;09755 P002.0758;09901 P002.0721;10305 P002.0732;10527 P002.0722;09783 P002.0759;09936 P002.0723;10344 P002.0733;10569 P002.0724;10950 P002.0738;11044 P002.0725;11227 P002.0734;11452 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4819499) 67108864, degreeTerms% "04234 1;04237 -1;16036 -1;16093 -1;16938 -1;17242 -2;16950 -1;18869 -1;19346 -1;17122 -1;17334 -2;19112 -1;19621 -2;19117 -1;19627 -2;20837 -1;20969 -2;17282 -1;19517 -1;19511 -1;20936 -1;20152 -1;20431 -1;21114 -1;21159 -2;21119 -1;21220 -1;21254 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04237 P006.1925;16036 P005.1856;16093 P005.1857;16938 P005.1858;17242 P005.1859;16950 P005.1860;17242 P006.1926;18869 P005.1862;19346 P005.1863;17122 P005.1864;17334 P005.1865;19112 P005.1866;19621 P005.1867;19117 P005.1868;19627 P005.1869;20837 P005.1870;20969 P005.1871;17282 P006.1927;17334 P006.1928;19517 P005.1874;19627 P005.1875;19511 P005.1876;19621 P005.1877;20936 P006.1929;20969 P006.1930;20152 P005.1880;20431 P005.1881;21114 P005.1882;21159 P005.1883;21119 P005.1884;21159 P006.1931;21220 P005.1886;21254 P005.1887"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4819499) 67108864, degreeTerms% "04234 1;04237 -1;16036 -1;16093 -1;16950 -1;17242 -2;16938 -1;18869 -1;19346 -1;17282 -1;17334 -2;19511 -1;19621 -2;19517 -1;19627 -2;20936 -1;20969 -2;17122 -1;19117 -1;19112 -1;20837 -1;20152 -1;20431 -1;21119 -1;21159 -2;21114 -1;21220 -1;21254 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04237 P006.1925;16036 P005.1856;16093 P005.1857;16938 P005.1858;17242 P005.1859;16950 P005.1860;17242 P006.1926;18869 P005.1862;19346 P005.1863;17122 P005.1864;17334 P005.1865;19112 P005.1866;19621 P005.1867;19117 P005.1868;19627 P005.1869;20837 P005.1870;20969 P005.1871;17282 P006.1927;17334 P006.1928;19517 P005.1874;19627 P005.1875;19511 P005.1876;19621 P005.1877;20936 P006.1929;20969 P006.1930;20152 P005.1880;20431 P005.1881;21114 P005.1882;21159 P005.1883;21119 P005.1884;21159 P006.1931;21220 P005.1886;21254 P005.1887"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1829395) 33554432, degreeTerms% "04234 1;04236 -1;16863 -1;16938 -1;16950 -1;17242 -1;18833 -1;18869 -2;19346 -1;19022 -1;19112 -1;19511 -1;19621 -1;20810 -2;20837 -2;20936 -2;20969 -2;19027 -1;19517 -1;19117 -1;19627 -1;21094 -1;21114 -1;21119 -1;21159 -1;21183 -1;21220 -2;21254 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04236 P006.1925;16863 P005.1904;16938 P005.1858;16950 P005.1889;17242 P005.1859;18833 P005.1905;18869 P005.1862;18869 P006.1932;19346 P005.1863;19022 P005.1906;19112 P005.1866;19511 P005.1893;19621 P005.1867;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;19027 P005.1908;19517 P005.1874;19117 P005.1897;19627 P005.1875;20810 P006.1933;20936 P006.1929;20837 P006.1934;20969 P006.1930;21094 P005.1910;21114 P005.1882;21119 P005.1901;21159 P005.1883;21183 P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1829395) 33554432, degreeTerms% "04234 1;04236 -1;16863 -1;16950 -1;16938 -1;17242 -1;18833 -1;18869 -2;19346 -1;19027 -1;19117 -1;19517 -1;19627 -1;20810 -2;20837 -2;20936 -2;20969 -2;19022 -1;19511 -1;19112 -1;19621 -1;21094 -1;21119 -1;21114 -1;21159 -1;21183 -1;21220 -2;21254 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04236 P006.1925;16863 P005.1904;16938 P005.1858;16950 P005.1889;17242 P005.1859;18833 P005.1905;18869 P005.1862;18869 P006.1932;19346 P005.1863;19022 P005.1906;19112 P005.1866;19511 P005.1893;19621 P005.1867;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;19027 P005.1908;19517 P005.1874;19117 P005.1897;19627 P005.1875;20810 P006.1933;20936 P006.1929;20837 P006.1934;20969 P006.1930;21094 P005.1910;21114 P005.1882;21119 P005.1901;21159 P005.1883;21183 P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5565935) 67108864, degreeTerms% "04234 1;04235 -1;17019 -1;17122 -1;17282 -1;17334 -1;19022 -1;19112 -1;19511 -1;19621 -1;19027 -1;19117 -1;19517 -1;19627 -1;20810 -1;20837 -1;20936 -1;20969 -1;20112 -1;20152 -2;20431 -1;21094 -2;21114 -2;21119 -2;21159 -2;21183 -1;21220 -2;21254 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04235 P006.1925;17019 P005.1916;17122 P005.1864;17282 P005.1892;17334 P005.1865;19022 P005.1906;19112 P005.1866;19511 P005.1893;19621 P005.1867;19027 P005.1913;19117 P005.1868;19517 P005.1894;19627 P005.1869;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;20112 P005.1917;20152 P005.1880;20152 P006.1936;20431 P005.1881;21094 P005.1910;21114 P005.1882;21119 P005.1901;21159 P005.1883;21094 P006.1937;21119 P005.1884;21114 P006.1922;21159 P006.1931;21183 P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04234 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (5565935) 67108864, degreeTerms% "04234 1;04235 -1;17019 -1;17282 -1;17122 -1;17334 -1;19027 -1;19517 -1;19117 -1;19627 -1;19022 -1;19511 -1;19112 -1;19621 -1;20810 -1;20936 -1;20837 -1;20969 -1;20112 -1;20152 -2;20431 -1;21094 -2;21114 -2;21119 -2;21159 -2;21183 -1;21220 -2;21254 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04235 P006.1925;17019 P005.1916;17122 P005.1864;17282 P005.1892;17334 P005.1865;19022 P005.1906;19112 P005.1866;19511 P005.1893;19621 P005.1867;19027 P005.1913;19117 P005.1868;19517 P005.1894;19627 P005.1869;20810 P005.1907;20837 P005.1870;20936 P005.1895;20969 P005.1871;20112 P005.1917;20152 P005.1880;20152 P006.1936;20431 P005.1881;21094 P005.1910;21114 P005.1882;21119 P005.1901;21159 P005.1883;21094 P006.1937;21119 P005.1884;21114 P006.1922;21159 P006.1931;21183 P005.1911;21220 P005.1886;21220 P006.1935;21254 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4402067) 33554432, degreeTerms% "01398 1;01402 -1;04244 -1;04358 -1;06310 -1;06752 -1;06324 -1;06758 -1;09140 -1;09295 -1;07586 -1;07773 -1;10331 -1;10611 -1;10338 -1;10618 -1;11240 -1;11465 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01402 P002.0708;04244 P002.0760;04358 P002.0712;06310 P002.0728;06752 P002.0714;06324 P002.0729;06758 P002.0716;09140 P002.0730;09295 P002.0718;07586 P002.0731;07773 P002.0720;10331 P002.0732;10611 P002.0722;10338 P002.0748;10618 P002.0724;11240 P002.0734;11465 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (10154079) 67108864, degreeTerms% "01398 1;01407 -1;04114 -1;04358 -1;05627 -1;06752 -1;05641 -1;06758 -1;08433 -1;09295 -1;07238 -1;07773 -1;09971 -1;10611 -1;09978 -1;10618 -1;11062 -1;11465 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01407 P002.0708;04114 P002.0711;04358 P002.0712;05627 P002.0713;06752 P002.0714;05641 P002.0715;06758 P002.0716;08433 P002.0717;09295 P002.0718;07238 P002.0719;07773 P002.0720;09971 P002.0721;10611 P002.0722;09978 P002.0723;10618 P002.0724;11062 P002.0725;11465 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2784325) 67108864, degreeTerms% "01398 1;01401 -1;05033 -1;06310 -1;05627 -1;06752 -1;07464 -1;09140 -1;08433 -1;09295 -1;09772 -1;10331 -1;09971 -1;10611 -1;10968 -1;11240 -1;11062 -1;11465 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01401 P002.0708;05033 P002.0751;05627 P002.0713;06310 P002.0728;06752 P002.0714;07464 P002.0736;08433 P002.0717;09140 P002.0730;09295 P002.0718;09772 P002.0737;09971 P002.0721;10331 P002.0732;10611 P002.0722;10968 P002.0738;11062 P002.0725;11240 P002.0734;11465 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2314763) 33554432, degreeTerms% "01398 1;01400 -1;05059 -1;06324 -1;05641 -1;06758 -1;07464 -1;09140 -1;08433 -1;09295 -1;09779 -1;10338 -1;09978 -1;10618 -1;10968 -1;11240 -1;11062 -1;11465 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01400 P002.0708;05059 P002.0739;05641 P002.0715;06324 P002.0729;06758 P002.0716;07464 P002.0736;08433 P002.0717;09140 P002.0730;09295 P002.0718;09779 P002.0750;09978 P002.0723;10338 P002.0748;10618 P002.0724;10968 P002.0738;11062 P002.0725;11240 P002.0734;11465 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01398 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6635875) 67108864, degreeTerms% "01398 1;01399 -1;07029 -1;07586 -1;07238 -1;07773 -1;09772 -1;10331 -1;09971 -1;10611 -1;09779 -1;10338 -1;09978 -1;10618 -1;10968 -1;11240 -1;11062 -1;11465 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01399 P002.0708;07029 P002.0741;07238 P002.0719;07586 P002.0731;07773 P002.0720;09772 P002.0737;09971 P002.0721;10331 P002.0732;10611 P002.0722;09779 P002.0750;09978 P002.0723;10338 P002.0748;10618 P002.0724;10968 P002.0738;11062 P002.0725;11240 P002.0734;11465 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (6361153) 67108864, degreeTerms% "04238 1;04244 -1;16037 -1;16094 -1;16939 -1;17243 -1;16952 -1;17248 -1;18870 -1;19347 -1;17120 -1;17332 -1;19111 -1;19620 -1;19118 -1;19628 -1;20838 -1;20970 -1;17286 -1;17339 -1;19524 -1;19634 -1;19526 -1;19636 -1;20940 -1;20975 -1;20150 -1;20425 -1;21113 -1;21160 -1;21120 -1;21164 -1;21221 -1;21255 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04244 P005.1855;16037 P005.1856;16094 P005.1857;16939 P005.1858;17243 P005.1859;16952 P005.1860;17248 P005.1861;18870 P005.1862;19347 P005.1863;17120 P005.1864;17332 P005.1865;19111 P005.1866;19620 P005.1867;19118 P005.1868;19628 P005.1869;20838 P005.1870;20970 P005.1871;17286 P005.1872;17339 P005.1873;19524 P005.1874;19634 P005.1875;19526 P005.1876;19636 P005.1877;20940 P005.1878;20975 P005.1879;20150 P005.1880;20425 P006.1938;21113 P005.1882;21160 P005.1883;21120 P005.1884;21164 P005.1885;21221 P005.1886;21255 P005.1887"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5397679) 16777216, degreeTerms% "04238 1;04243 -1;16040 -1;16094 -1;16955 -1;17243 -1;16956 -1;17248 -1;18874 -1;19347 -1;17280 -1;17332 -1;19510 -1;19620 -1;19518 -1;19628 -1;20937 -1;20970 -1;17126 -1;17339 -1;19123 -1;19634 -1;19125 -1;19636 -1;20842 -1;20975 -1;20145 -1;20425 -1;21124 -1;21160 -1;21126 -1;21164 -1;21223 -1;21255 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04243 P005.1855;16040 P005.1888;16094 P005.1857;16955 P005.1889;17243 P005.1859;16956 P005.1890;17248 P005.1861;18874 P005.1891;19347 P005.1863;17280 P005.1892;17332 P005.1865;19510 P005.1893;19620 P005.1867;19518 P005.1894;19628 P005.1869;20937 P005.1895;20970 P005.1871;17126 P005.1896;17339 P005.1873;19123 P005.1897;19634 P005.1875;19125 P005.1898;19636 P005.1877;20842 P005.1899;20975 P005.1879;20145 P005.1900;20425 P006.1938;21124 P005.1901;21160 P005.1883;21126 P006.1922;21164 P005.1885;21223 P005.1903;21255 P005.1887"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-20742565) 67108864, degreeTerms% "04238 1;04242 -1;16864 -1;16939 -1;16955 -1;17243 -1;18834 -1;18870 -1;18874 -1;19347 -1;19021 -1;19111 -1;19510 -1;19620 -1;20811 -1;20838 -1;20937 -1;20970 -1;19033 -1;19524 -1;19123 -1;19634 -1;20813 -1;20940 -1;20842 -1;20975 -1;21093 -1;21113 -1;21124 -1;21160 -1;21184 -1;21221 -1;21223 -1;21255 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04242 P005.1855;16864 P005.1904;16939 P005.1858;16955 P005.1889;17243 P005.1859;18834 P005.1905;18870 P005.1862;18874 P005.1891;19347 P005.1863;19021 P005.1906;19111 P005.1866;19510 P005.1893;19620 P005.1867;20811 P005.1907;20838 P005.1870;20937 P005.1895;20970 P005.1871;19033 P005.1908;19524 P005.1874;19123 P005.1897;19634 P005.1875;20813 P005.1909;20940 P005.1878;20842 P005.1899;20975 P005.1879;21093 P005.1910;21113 P005.1882;21124 P005.1901;21160 P005.1883;21184 P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-6441979) 33554432, degreeTerms% "04238 1;04241 -1;16869 -1;16952 -1;16956 -1;17248 -1;18834 -1;18870 -1;18874 -1;19347 -1;19028 -1;19118 -1;19518 -1;19628 -1;20811 -1;20838 -1;20937 -1;20970 -1;19035 -1;19526 -1;19125 -1;19636 -1;20813 -1;20940 -1;20842 -1;20975 -1;21098 -1;21120 -1;21126 -1;21164 -1;21184 -1;21221 -1;21223 -1;21255 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04241 P005.1855;16869 P005.1912;16952 P005.1860;16956 P005.1890;17248 P005.1861;18834 P005.1905;18870 P005.1862;18874 P005.1891;19347 P005.1863;19028 P005.1913;19118 P005.1868;19518 P005.1894;19628 P005.1869;20811 P005.1907;20838 P005.1870;20937 P005.1895;20970 P005.1871;19035 P005.1914;19526 P005.1876;19125 P005.1898;19636 P005.1877;20813 P005.1909;20940 P005.1878;20842 P005.1899;20975 P005.1879;21098 P006.1937;21120 P005.1884;21126 P006.1922;21164 P005.1885;21184 P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1297563) 16777216, degreeTerms% "04238 1;04240 -1;17017 -1;17120 -1;17280 -1;17332 -1;19021 -1;19111 -1;19510 -1;19620 -1;19028 -1;19118 -1;19518 -1;19628 -1;20811 -1;20838 -1;20937 -1;20970 -1;20106 -1;20150 -1;20145 -1;20425 -1;21093 -1;21113 -1;21124 -1;21160 -1;21098 -1;21120 -1;21126 -1;21164 -1;21184 -1;21221 -1;21223 -1;21255 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04240 P005.1855;17017 P005.1916;17120 P005.1864;17280 P005.1892;17332 P005.1865;19021 P005.1906;19111 P005.1866;19510 P005.1893;19620 P005.1867;19028 P005.1913;19118 P005.1868;19518 P005.1894;19628 P005.1869;20811 P005.1907;20838 P005.1870;20937 P005.1895;20970 P005.1871;20106 P006.1939;20150 P005.1880;20145 P005.1900;20425 P006.1938;21093 P005.1910;21113 P005.1882;21124 P005.1901;21160 P005.1883;21098 P006.1937;21120 P005.1884;21126 P006.1922;21164 P005.1885;21184 P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04238 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (4740397) 33554432, degreeTerms% "04238 1;04239 -1;17023 -1;17286 -1;17126 -1;17339 -1;19033 -1;19524 -1;19123 -1;19634 -1;19035 -1;19526 -1;19125 -1;19636 -1;20813 -1;20940 -1;20842 -1;20975 -1;20106 -1;20150 -1;20145 -1;20425 -1;21093 -1;21113 -1;21124 -1;21160 -1;21098 -1;21120 -1;21126 -1;21164 -1;21184 -1;21221 -1;21223 -1;21255 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04239 P005.1855;17023 P005.1918;17286 P005.1872;17126 P005.1896;17339 P005.1873;19033 P005.1908;19524 P005.1874;19123 P005.1897;19634 P005.1875;19035 P005.1914;19526 P005.1876;19125 P005.1898;19636 P005.1877;20813 P005.1909;20940 P005.1878;20842 P005.1899;20975 P005.1879;20106 P006.1939;20150 P005.1880;20145 P005.1900;20425 P006.1938;21093 P005.1910;21113 P005.1882;21124 P005.1901;21160 P005.1883;21098 P006.1937;21120 P005.1884;21126 P006.1922;21164 P005.1885;21184 P005.1911;21221 P005.1886;21223 P005.1903;21255 P005.1887"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1659999) 33554432, degreeTerms% "01379 1;01386 -1;04102 -1;04352 -1;05620 -2;06745 -2;08420 -1;09275 -1;07219 -1;07753 -1;09950 -2;10583 -2;11050 -1;11458 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01386 P002.0708;04102 P002.0711;04352 P002.0712;05620 P002.0713;06745 P002.0714;05620 P002.0715;06745 P002.0716;08420 P002.0717;09275 P002.0718;07219 P002.0719;07753 P002.0720;09950 P002.0721;10583 P002.0722;09950 P002.0723;10583 P002.0724;11050 P002.0725;11458 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01379 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1181989) 33554432, degreeTerms% "01379 1;01382 -1;04249 -1;04352 -1;06303 -2;06745 -2;09128 -1;09275 -1;07568 -1;07753 -1;10312 -2;10583 -2;11233 -1;11458 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01382 P002.0708;04249 P002.0727;04352 P002.0712;06303 P002.0728;06745 P002.0714;06303 P002.0729;06745 P002.0716;09128 P005.1853;09275 P002.0718;07568 P002.0731;07753 P002.0720;10312 P002.0732;10583 P002.0722;10312 P002.0748;10583 P002.0724;11233 P002.0734;11458 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02864
end
