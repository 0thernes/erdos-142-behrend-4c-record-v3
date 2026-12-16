module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Behrend4cV3.RatMath

@[expose] public section

/-!
# Exact Rational Geometry, Marked-Memory Legality, Quadratic Envelope, 3-Region Chord Allowance,
  σ-Asymmetric Concavity & 10-Term `atanh` Taylor Log Certificate (ZERO `Nat.gcd`, ZERO Axioms `[]`!)

Certifies inside the Lean 4.35.0 kernel for `n = 73,728`, `j0 = 27,172`, `j1 = 31,050`, `q = 666 = 18*37`,
`κ = 7/1000`, `d0 = 27/12500`, `c0 = -9/20000`, `λ = 580,518,449 / 10^9`, `Λ = 5,805,184,498 / 10^10`:
1. Strict beat over ALL prior Behrend 4c records (`[Don2026-4c2]` PR #932 certified `λ` AND raw `G_hat(T)`,
   `[Kaw2026b]` PR #865 certified `λ` AND raw `G_hat(T)`, `[Don2026-4c]` PR #860, and `[Gu2026]` PR #840).
2. All derived rational identities, marked-memory legality (`2*c0 ≥ -κ*x_min`), plateau cancellation,
   quadratic concave slope-envelope positivity (`Q_+, Q_- > 0`), signed `Ψ_{χ,-} > 0`, 3-region chord allowance
   at `Λ - λ = 8e-10`, and σ-asymmetric marked concavity `Φ''(t) < 0` (including the `c'(t)` boundary term).
3. Exact 10-term `atanh` Taylor conversion proving `C_4c < 2.505332199 < 2.505332200` and `C_nat < 2.085825875`.
-/

namespace Behrend4cV3.CertParams

open Behrend4cV3.Q

def qA : Q := mkQ 4608 6793
def qB : Q := mkQ 2048 1725
def qG : Q := mkQ (-1985536) 11717925
def qBeta : Q := mkQ 9216 6793
def qT : Q := mkQ 37 3450
def qR : Q := mkQ 6793 18432
def qKappa : Q := mkQ 7 1000
def qD0 : Q := mkQ 27 12500
def qC0 : Q := mkQ (-9) 20000
def qDeltaHMax : Q := mkQ 1 25000
def qLL : Q := mkQ (-1) 2
def qRR : Q := mkQ 5 6
def qLo : Q := mkQ (-1) 3
def qHi : Q := mkQ 2 3

def qLam : Q := mkQ 580518449 1000000000
def qAux : Q := mkQ 2902592249 5000000000

-- Historical benchmark constants
def qPR932Lam : Q := mkQ 145129603 250000000
def qPR932Ghat : Q := mkQ 145129605073 250000000000
def qPR932C4c : Q := mkQ 1252666173 500000000
def qKawLam : Q := mkQ 4644147 8000000
def qKawGhat : Q := mkQ 36282399851 62500000000
def qKawC4c : Q := mkQ 626333123 250000000
def qDonPR860C4c : Q := mkQ 501066523 200000000
def qGuLam : Q := mkQ 14512951 25000000
def qGuC4c : Q := mkQ 1252666911 500000000

def qTargetC4c : Q := mkQ 2505332199 1000000000
def qTargetC4cTight : Q := mkQ 1252666099 500000000
def qTargetCnat : Q := mkQ 16686607 8000000

-- Quadratic slope envelope & signed chi parameters
def qB0Sl : Q := mkQ 2171 2000
def qB1Sl : Q := mkQ (-867) 2000
def qB2Sl : Q := mkQ (-3947) 2000
def qAlpha1 : Q := mkQ (-7589) 50000
def qC0p : Q := mkQ 2707 12500
def qC1p : Q := mkQ 823 2000
def qC0m : Q := mkQ 2707 12500
def qC1m : Q := mkQ 2023 5000

-- Derived reduced rationals (every identity verified exact below!)
def qBt0 : Q := mkQ 506411 431250
def qBtT : Q := mkQ 379904 330625
def qInvB : Q := mkQ 1725 2048
def qInvBeta : Q := mkQ 6793 9216
def qInvT : Q := mkQ 3450 37
def qInvBtT : Q := mkQ 330625 379904
def qInvBtTmG : Q := mkQ 6737806875 8883746816
def qAMin0r : Q := mkQ (-12289) 31050
def qAMax0r : Q := mkQ (-1) 3
def qSHiCell : Q := mkQ (-17813) 73728
def qXMinMark : Q := mkQ 211899 512000

def qQ0p : Q := mkQ 325536625 746380863
def qQ1pPos : Q := mkQ (-2476125071360) 38871266551419
def qQ1pNeg : Q := mkQ (-2493910537925) 38871266551419
def qQ2p : Q := mkQ (-444584803119923200) 18219623444181459423
def qQ0m : Q := mkQ 324875000 746380863
def qQ1mPos : Q := mkQ (-7506744320000) 116613799654257
def qQ1mNeg : Q := mkQ (-7560100719695) 116613799654257
def qQ2m : Q := mkQ (-444584803119923200) 18219623444181459423

-- Concavity derived rationals (with exact c'(t) boundary term!)
def qBPrimeAbs : Q := mkQ 250333 106375
def qBetaM : Q := mkQ (-6761) 319125
def qWeightedBeta2 : Q := mkQ 95715273307 101840765625
def qCoeffBdry : Q := mkQ 2657247 7200580
def qNegCurvLB : Q := mkQ 67823766093121554400 151360526811526883221
def qDeltaPrimeAbs : Q := mkQ 1863 9250
def qCPrimeAbs : Q := mkQ 621 14800
def qKinkGap : Q := mkQ 8441124453 710699745280
def qTermVUB : Q := mkQ 190017081311696163437837335 3131945492538783961753794816
def qCBdryUB : Q := mkQ 4164922800 113532822383
def qPosCurvUB : Q := mkQ 9300271990745654152632000809409552487 48936648320918499402403044000000000000

/-- Verify EVERY reduced rational definition & reciprocal is algebraically exact! -/
theorem derived_identities_exact :
    (qA ≈ mkQ 73728 108688) ∧
    (qB ≈ mkQ 73728 62100) ∧
    (qG ≈ qB - ofNat 2 * qA) ∧
    (qBeta ≈ qB - qG) ∧
    (qT ≈ ofNat 666 * qB * mkQ 1 73728) ∧
    (qR ≈ mkQ 27172 73728) ∧
    (qB * qInvB ≈ ofNat 1) ∧
    (qBeta * qInvBeta ≈ ofNat 1) ∧
    (qT * qInvT ≈ ofNat 1) ∧
    (qBt0 ≈ qB - ofNat 6 * qD0) ∧
    (qBtT ≈ qB * (ofNat 1 - ofNat 3 * qT)) ∧
    (qBtT * qInvBtT ≈ ofNat 1) ∧
    ((qBtT - qG) * qInvBtTmG ≈ ofNat 1) ∧
    (qAMin0r ≈ qG * qR + qLo) ∧
    (qXMinMark * qB ≈ mkQ 1 2 - ofNat 4 * qD0) ∧
    (qQ0p * (ofNat 4 * qLam) ≈ (qB0Sl + qKappa * qB1Sl * mkQ 1 3) - (qB1Sl + ofNat 2 * qKappa * qB2Sl * mkQ 1 3) * mkQ 1 3 + qB2Sl * mkQ 1 9) ∧
    (qQ1pPos * (ofNat 4 * qLam) ≈ (qB1Sl + ofNat 2 * qKappa * qB2Sl * mkQ 1 3) * qG - ofNat 2 * qB2Sl * qG * mkQ 1 3) ∧
    (qQ1pNeg * (ofNat 4 * qLam) ≈ qQ1pPos * (ofNat 4 * qLam) + qKappa * qAlpha1) ∧
    (qQ2p * (ofNat 4 * qLam) ≈ qB2Sl * qG * qG) ∧
    (qQ0m * (ofNat 4 * qLam) ≈ qB0Sl - qB1Sl * mkQ 1 3 + qB2Sl * mkQ 1 9) ∧
    (qQ1mPos * (ofNat 4 * qLam) ≈ qB1Sl * qG - ofNat 2 * qB2Sl * qG * mkQ 1 3) ∧
    (qQ1mNeg * (ofNat 4 * qLam) ≈ qQ1mPos * (ofNat 4 * qLam) + qKappa * qAlpha1) ∧
    (qQ2m * (ofNat 4 * qLam) ≈ qB2Sl * qG * qG) ∧
    (qBPrimeAbs ≈ ofNat 3 * qB - ofNat 6 * qD0 * qInvT) ∧
    (qBetaM ≈ qB - ofNat 6 * qD0 * qInvT) ∧
    (qWeightedBeta2 ≈ mkQ 2 3 * qB * qB + mkQ 1 3 * qBetaM * qBetaM) ∧
    (qCoeffBdry ≈ mkQ 2 5 - (ofNat 0 - qG) * mkQ 42 100 * mkQ 1 2 * qInvBtT) ∧
    (qNegCurvLB * qLam ≈ mkQ 3 4 * qCoeffBdry * qWeightedBeta2) ∧
    (qDeltaPrimeAbs ≈ qD0 * qInvT) ∧
    (qCPrimeAbs ≈ (ofNat 0 - qC0) * qInvT) ∧
    (qKinkGap ≈ ofNat 6 * (qD0 - qC0) * qInvBtTmG) ∧
    (qTermVUB * qLam ≈ mkQ 3 4 * ((ofNat 0 - qG) * qBPrimeAbs * qInvBtT) * mkQ 42 100 * (qBPrimeAbs * mkQ 61 450 + mkQ 4 3 * qDeltaPrimeAbs * qKinkGap)) ∧
    (qCBdryUB * qLam ≈ qCPrimeAbs * ((ofNat 0 - qBetaM) + qB) * mkQ 42 100) ∧
    (qPosCurvUB ≈ qTermVUB + qCBdryUB + mkQ 1 20 + ofNat 2 * qLam * qBPrimeAbs * mkQ 1 64) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

/-- **Strict Beat Over ALL Prior Behrend 4c Records** (including PR #932 `[Don2026-4c2]` certified `λ`
AND raw `G_hat(T)`, `[Kaw2026b]` PR #865 certified `λ` AND raw `G_hat(T)`, `[Don2026-4c]` PR #860, `[Gu2026]`). -/
theorem beats_all_prior_records :
    (qGuLam <q qKawLam) ∧
    (qKawLam <q qKawGhat) ∧
    (qKawGhat <q qPR932Lam) ∧
    (qPR932Lam <q qPR932Ghat) ∧
    (qPR932Ghat <q qLam) ∧
    (qTargetC4c <q mkQ 25053322 10000000) ∧
    (qTargetC4c <q qPR932C4c) ∧
    (qPR932C4c <q qKawC4c) ∧
    (qKawC4c <q qDonPR860C4c) ∧
    (qDonPR860C4c <q qGuC4c) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

/-- **All 34 Parameter, Marked-Memory Legality, Plateau, Quadratic Envelope, Signed χ,
    3-Region Chord Allowance (`Λ - λ = 8e-10`) & σ-Asymmetric Concavity Inequalities.** -/
theorem geometry_chord_and_concavity_verified :
    (mkQ 2 3 <q qA) ∧ (qA <q mkQ 7 10) ∧
    (mkQ (-17) 100 <q qG) ∧ (qG <q mkQ (-4) 25) ∧
    (ofNat 0 <q qT) ∧ (qT <q mkQ 11 1000) ∧
    (ofNat 0 ≤q qD0) ∧ (qD0 <q mkQ 1 32) ∧
    (qC0 ≤q ofNat 0) ∧
    (mkQ 2 5 <q qXMinMark) ∧
    (ofNat 0 - qKappa * qXMinMark ≤q ofNat 2 * qC0) ∧
    (mkQ 113 100 <q qBtT) ∧ (qBtT <q qBt0) ∧ (qBt0 <q qB) ∧ (qB <q mkQ 6 5) ∧
    ((mkQ 1 2 + qT + ofNat 2 * qD0) <q qHi * qBt0) ∧
    ((mkQ 1 2 + qT) <q qHi * qBtT) ∧
    ((mkQ 1 2 + ofNat 2 * qD0) ≤q mkQ 1 2 * qBt0) ∧
    ((mkQ 1 2 + qT) * qInvB ≤q qAMin0r + ofNat 1 - qKappa) ∧
    ((mkQ 1 2 + qT) * qInvB ≤q ofNat 0 - ofNat 2 * qAMax0r - ofNat 2 * qKappa) ∧
    (ofNat 0 - ofNat 2 * qAMin0r + ofNat 2 * qKappa ≤q qRR) ∧
    (qB2Sl <q ofNat 0) ∧
    (ofNat 0 <q qB1Sl + ofNat 2 * qB2Sl * qSHiCell) ∧
    (ofNat 0 <q qC0m - qC1m * (ofNat 1 + (qB + qG) * qInvBeta) * qKappa) ∧
    (ofNat 0 <q qQ0p + qQ1pPos * qR + qQ2p * qR * qR) ∧
    (ofNat 0 <q qQ0m + qQ1mPos * qR + qQ2m * qR * qR) ∧
    (mkQ 3 2 * qB * qB * mkQ 108 100 + mkQ 1 2 * qBeta * qB * qB * qC0p + mkQ 18 100 <q ofNat 5) ∧
    (qB * qDeltaHMax * mkQ 1 2 <q mkQ 3 100000) ∧
    (mkQ 5 (8 * 73728 * 73728) ≤q mkQ 3 20 * (qAux - qLam)) ∧
    (mkQ 5 (8 * 73728 * 73728) + mkQ 3 (100000 * 4 * 73728) ≤q mkQ 2 5 * (qAux - qLam)) ∧
    (mkQ 5 (8 * 73728 * 73728) + mkQ 1 (1000000 * 4 * 73728) ≤q mkQ 3 4 * (qAux - qLam)) ∧
    (ofNat 0 <q qBPrimeAbs) ∧
    (mkQ 1 4 <q qHi - qBt0 * mkQ 1 3 - ofNat 2 * qD0) ∧
    (qPosCurvUB <q qNegCurvLB) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), le_of_leB (by decide), lt_of_ltB (by decide),
   le_of_leB (by decide), lt_of_ltB (by decide), le_of_leB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), le_of_leB (by decide), le_of_leB (by decide), le_of_leB (by decide),
   le_of_leB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide), lt_of_ltB (by decide),
   le_of_leB (by decide), le_of_leB (by decide), le_of_leB (by decide), lt_of_ltB (by decide),
   lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

-- Exact 10-term atanh Taylor chain for ln(1/λ) (both UB and LB) and ln(2) (both LB and UB)
def zInvLam : Q := mkQ 419481551 1580518449
def zTwo : Q := mkQ 1 3

theorem zInvLam_exact : zInvLam * (ofNat 1 + qLam) ≈ (ofNat 1 - qLam) :=
  eqv_of_eqvB (by decide)

def lamAZ2 : Q := mkQ 175964771629365601 2498038567629365601
def lamAP0 : Q := mkQ 419481551 1580518449
def lamAP1 : Q := mkQ 73813975324447079453527151 3948196042451746526546472849
def lamAP2 : Q := mkQ 12988659311021957979928516420961287958932751 9862745986606090834944843460799950722041067249
def lamAP3 : Q := mkQ 2285546469435611985375324496618649309875328928122795151698351 24637519857273753398168130591451682781915363872790352418848301649
def lamAP4 : Q := mkQ 402175662542540289601196392076735212525938984104724734669199367241139847823951 61545474814204178957593827396702701915009902880570297162737182938741962078152176049
def lamAP5 : Q := mkQ 70768748614186907381607261889379943718169280047210844774500956984578271053856078280990463309551 153742969748943803193911214784462150710215554991653055714549914562486501677763885012611135031536690449
def lamAP6 : Q := mkQ 12452806688391382512188391540858359853334549698274109046111769230293670265241964775023594604267653643905014155151 384055867934736464449616829917768696059348004195946085865215705016920404031082360264069272509480313595557789720985844849
def lamAP7 : Q := mkQ 2191255285067426147706897204349815302363245329013093418446739215559142305769894784206931915190347703452330362019023406091116360751 959386370225341879316689313231813871722463511330329035872934525000521644021478827945218319436409172887519654364035508951860169938883639249
def lamAP8 : Q := mkQ 385583735818530061071543324658621584433485545147449256183355917932460625681859662712462789638221968218219433351270224439113534961505612165985926351 2396584154080849274781430308516432101880722361250148561419499798107048758844501918384198804645593740553900489948137271787353931775333719690864551068014073649
def lamAP9 : Q := mkQ 67849154017305279382324534562991568801806942002233944244961592845320990951094913494435395045397335275484402216468600423548845540029406698285018985295224916438851951 5986759647463359550998163712509984973493977400398031500107817622217190297698069552475688952809516160106691062696186389485375017342818762554842869609846698466496290321561148049
def lamAS1 : Q := mkQ 838963102 1580518449
def lamAS2 : Q := mkQ 6434914507490802211628217208 11844588127355239579639418547
def lamAS3 : Q := mkQ 26817085017138290847304440677726227655370302182 49313729933030454174724217303999753610205336245
def lamAS4 : Q := mkQ 468953643974143757485216308902818238106599851981337658081799273184 862313195004581368935884570700808897367037735547662334659690557715
def lamAS5 : Q := mkQ 10543206753996051918651902661047806793304970862279234699150281814114771826300649768826 19386824566474316371642055629961351103228119407379643606262212625703718054617935455435
def lamAS6 : Q := mkQ 32190083629112187198744696989064552935879053050609096106117684620079228830190238085966606554742048568424 59191043353343364229655817692017928023432988671786426450101717106557303145939095729855286987141625822865
def lamAS7 : Q := mkQ 1045356924798240836043001732541329897443755006671505942478850679617786550750141783914131536975353107076052075480250584442982 1922199619013356004570332233738432323777036761000710159755404603609686622175567213121666708909948969545766737553534153469245
def lamAS8 : Q := mkQ 7834025749640201054979683085274229960697040439957381281941484803478366641693393815366111699013522045453492653528159006626438422580472804210048 14405186348933508317940090038175685283912789622624890473632111892882832484982504601597453066337683730906107610275993166912180451632337843323735
def lamAS9 : Q := mkQ 110894957957475417816699145620016773517706558921370608219755898101357621762480014156900801220470168332617127590090256924002037342121024534157754135621345531406982 203913362749969060544777997800120625388521262106968890348378140321938243646284445725719555293270343415028623187237259770027009285104269539897210327621977456425165
def lamAS10 : Q := mkQ 5263377756746347509482388211654486034062392976783388963497887768300801991229144734905391797472697168256761049984474709823984017481892789119173482495521544199730662933701257874999128 9678285447483979000536896430099329357924966275144463693546799585340643093113164709575485896446155967170878372320595360037899533661660953827597305654322320441414900378190575353234135

theorem lamA_chain_exact :
    (lamAZ2 ≈ zInvLam * zInvLam) ∧
    (lamAP0 ≈ zInvLam) ∧
    (lamAP1 ≈ lamAP0 * lamAZ2) ∧
    (lamAP2 ≈ lamAP1 * lamAZ2) ∧
    (lamAP3 ≈ lamAP2 * lamAZ2) ∧
    (lamAP4 ≈ lamAP3 * lamAZ2) ∧
    (lamAP5 ≈ lamAP4 * lamAZ2) ∧
    (lamAP6 ≈ lamAP5 * lamAZ2) ∧
    (lamAP7 ≈ lamAP6 * lamAZ2) ∧
    (lamAP8 ≈ lamAP7 * lamAZ2) ∧
    (lamAP9 ≈ lamAP8 * lamAZ2) ∧
    (lamAS1 ≈ ofNat 2 * lamAP0) ∧
    (lamAS2 ≈ lamAS1 + ofNat 2 * lamAP1 * mkQ 1 3) ∧
    (lamAS3 ≈ lamAS2 + ofNat 2 * lamAP2 * mkQ 1 5) ∧
    (lamAS4 ≈ lamAS3 + ofNat 2 * lamAP3 * mkQ 1 7) ∧
    (lamAS5 ≈ lamAS4 + ofNat 2 * lamAP4 * mkQ 1 9) ∧
    (lamAS6 ≈ lamAS5 + ofNat 2 * lamAP5 * mkQ 1 11) ∧
    (lamAS7 ≈ lamAS6 + ofNat 2 * lamAP6 * mkQ 1 13) ∧
    (lamAS8 ≈ lamAS7 + ofNat 2 * lamAP7 * mkQ 1 15) ∧
    (lamAS9 ≈ lamAS8 + ofNat 2 * lamAP8 * mkQ 1 17) ∧
    (lamAS10 ≈ lamAS9 + ofNat 2 * lamAP9 * mkQ 1 19) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

def lamZ21 : Q := mkQ 11939060891900777119044659730987985951423163992515453426699544251152890697215234160164545902926219264179750949546531069313768415961319609086366562817703262791396111025331058891137551 14955156494490656461349541709322892291198666199764689994632117812783065616633101987774815794447677388230282885994048449550064103207138257853561494439754273819493293483920795597698620983108862449
def lamTail : Q := mkQ 11939060891900777119044659730987985951423163992515453426699544251152890697215234160164545902926219264179750949546531069313768415961319609086366562817703262791396111025331058891137551 145967825853411083376741196809843891700693254595444923622020811990624432615816327489687064565839409575634022750019179003636312156550452471710339724393932501904726406712508334810723952042000000000
def lnInvLamUB : Q := mkQ 3666585470217538184427210561929006701451588452216053448585864002714389350134762146992966724058030576166438609342311677668701722518813278677860836855698669727065095692821924656104384611774089152343139 6742107908343204530088299139449879513763320736509005577177519285034951918091940350421155825231556488888959876800635858998957622198908849215828881530031348330477407999644047476572528620867938000000000
def lnInvLamLB : Q := lamAS10

theorem lam_tail_and_ub_exact :
    (lamZ21 ≈ lamAP9 * lamAZ2) ∧
    (lamTail * (ofNat 21 * (ofNat 1 - lamAZ2)) ≈ ofNat 2 * lamZ21) ∧
    (lnInvLamUB ≈ lamAS10 + lamTail) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

def twoAZ2 : Q := mkQ 1 9
def twoAP0 : Q := mkQ 1 3
def twoAP1 : Q := mkQ 1 27
def twoAP2 : Q := mkQ 1 243
def twoAP3 : Q := mkQ 1 2187
def twoAP4 : Q := mkQ 1 19683
def twoAP5 : Q := mkQ 1 177147
def twoAP6 : Q := mkQ 1 1594323
def twoAP7 : Q := mkQ 1 14348907
def twoAP8 : Q := mkQ 1 129140163
def twoAP9 : Q := mkQ 1 1162261467
def twoAS1 : Q := mkQ 2 3
def twoAS2 : Q := mkQ 56 81
def twoAS3 : Q := mkQ 842 1215
def twoAS4 : Q := mkQ 53056 76545
def twoAS5 : Q := mkQ 4297606 6200145
def twoAS6 : Q := mkQ 15757912 22733865
def twoAS7 : Q := mkQ 5531027882 7979586615
def twoAS8 : Q := mkQ 149337754816 215448838605
def twoAS9 : Q := mkQ 7616225505626 10987890768855
def twoAS10 : Q := mkQ 1302374561632216 1878929321474205

theorem twoA_chain_exact :
    (twoAZ2 ≈ zTwo * zTwo) ∧
    (twoAP0 ≈ zTwo) ∧
    (twoAP1 ≈ twoAP0 * twoAZ2) ∧
    (twoAP2 ≈ twoAP1 * twoAZ2) ∧
    (twoAP3 ≈ twoAP2 * twoAZ2) ∧
    (twoAP4 ≈ twoAP3 * twoAZ2) ∧
    (twoAP5 ≈ twoAP4 * twoAZ2) ∧
    (twoAP6 ≈ twoAP5 * twoAZ2) ∧
    (twoAP7 ≈ twoAP6 * twoAZ2) ∧
    (twoAP8 ≈ twoAP7 * twoAZ2) ∧
    (twoAP9 ≈ twoAP8 * twoAZ2) ∧
    (twoAS1 ≈ ofNat 2 * twoAP0) ∧
    (twoAS2 ≈ twoAS1 + ofNat 2 * twoAP1 * mkQ 1 3) ∧
    (twoAS3 ≈ twoAS2 + ofNat 2 * twoAP2 * mkQ 1 5) ∧
    (twoAS4 ≈ twoAS3 + ofNat 2 * twoAP3 * mkQ 1 7) ∧
    (twoAS5 ≈ twoAS4 + ofNat 2 * twoAP4 * mkQ 1 9) ∧
    (twoAS6 ≈ twoAS5 + ofNat 2 * twoAP5 * mkQ 1 11) ∧
    (twoAS7 ≈ twoAS6 + ofNat 2 * twoAP6 * mkQ 1 13) ∧
    (twoAS8 ≈ twoAS7 + ofNat 2 * twoAP7 * mkQ 1 15) ∧
    (twoAS9 ≈ twoAS8 + ofNat 2 * twoAP8 * mkQ 1 17) ∧
    (twoAS10 ≈ twoAS9 + ofNat 2 * twoAP9 * mkQ 1 19) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

def twoZ21 : Q := mkQ 1 10460353203
def twoTail : Q := mkQ 1 97629963228
def ln2LB : Q := twoAS10
def ln2UB : Q := mkQ 15628494739817537 22547151857690460

theorem two_tail_and_ub_exact :
    (twoZ21 ≈ twoAP9 * twoAZ2) ∧
    (twoTail * (ofNat 21 * (ofNat 1 - twoAZ2)) ≈ ofNat 2 * twoZ21) ∧
    (ln2UB ≈ twoAS10 + twoTail) :=
  ⟨eqv_of_eqvB (by decide), eqv_of_eqvB (by decide), eqv_of_eqvB (by decide)⟩

/-- **Headline Kernel Log Conversion (`C_4c < 2.505332199 < 2.505332200` and `C_nat < 2.085825875`):**
Purely inside the Lean 4.35.0 kernel (ZERO `native_decide`, ZERO `Nat.gcd`, ZERO axioms `[]`). -/
theorem v3_4c_conversion :
    (ofNat 8 * lnInvLamUB <q qTargetC4c * qTargetC4c * ln2LB) ∧
    (ofNat 8 * lnInvLamUB <q qTargetCnat * qTargetCnat) :=
  ⟨lt_of_ltB (by decide), lt_of_ltB (by decide)⟩

/-- **9th-Decimal Sharpness Lower Bound (`C_4c > 2.505332198`):**
Proves inside the kernel that `2.505332198` is strictly impossible for `λ = 580,518,449 / 10^9`. -/
theorem v3_4c_sharpness_lower :
    qTargetC4cTight * qTargetC4cTight * ln2UB <q ofNat 8 * lnInvLamLB :=
  lt_of_ltB (by decide)

end Behrend4cV3.CertParams

end
