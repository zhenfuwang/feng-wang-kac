import FengWangKac.SharpBalanceRate
import FengWangKac.SharpBalanceSnapshot
import FengWangKac.SharpBalanceSmoothed

/-! # The entropy inequality on the physical smoothed trajectory -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux Cross Common

variable {N r : ℕ} {hn : 1 ≤ N} {l L G H p M K d a b h T t η : ℝ}
  {u g : ℝ → Velocity → ℝ} {P : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

def trajectoryCost (l L G H p M K d : ℝ) (r : ℕ) :=
  rateCost (lowerScale l L) (upperScale l L) (2*G) (curvatureScale G H) M K d
    (commonExponent l L p) (commonTail l L M) (comparisonScale l L G H) r

structure Separation (l L G p M a b d : ℝ) : Prop where
  elliptic : ∀ f, GaussianProfile (lowerScale l L) (upperScale l L) f →
    LandauAnisotropicBounds f b a
  positive : 0 < d
  small : 2*d ≤ 1
  absorb : 2 * √(2*d) * nearCost (commonExponent l L p) (commonTail l L M)
    (hardyCost (lowerScale l L) (upperScale l L) (2*G)) ≤ a/2

theorem separation (hl : 0 < l) (hL : 0 < L) (G p M : ℝ) :
    ∃ a > (0:ℝ), ∃ b d, Separation l L G p M a b d := by
  have h₁ : 0 < lowerScale l L := by unfold lowerScale; positivity
  have h₂ : 0 < upperScale l L := by unfold upperScale; positivity
  obtain ⟨b,_,a,ha,he⟩ := landau_anisotropic_of_gaussian h₂ h₁
  obtain ⟨d,hd,hs,hu⟩ := small_scale (half_pos ha) (commonExponent l L p) (commonTail l L M)
    (hardyCost (lowerScale l L) (upperScale l L) (2*G))
  exact ⟨a,ha,b,d,fun f h => he f (fun v => (h.pos v).le) h.mass h.upper,hd,hs,hu⟩

theorem pointwise (s : Snapshot l L G H p M r (g t) (smooth h (u t)) (P t) (A t))
    (z : Separation l L G p M a b d) (hr : Reference l L G H u)
    (hp : 1 < p) (hM : 0 < M) (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N)
    (hb : (N:ℝ)*h^2 ≤ 1) (ht : 0 < t) (hK : 1 ≤ K) {W : Velocity → ℝ}
    (hw : DifferenceBound N r (smooth h (u t)) (g t) (First.phi (g t) (smooth h (u t))) W
      (budget N K (firstAction (g t) (smooth h (u t))))) :
    let B := trajectoryCost l L G H p M K d r
    let f := smooth h (u t)
    ∃ Z : ℝ, First.smoothedRate P A g u h t ≤ -(a/4)*Z^2 +
      B * √(First.entropy (g t) f) * Z +
      B/N * (1+√(First.loss (P t) f (shiftScore f (A t)) p)) * (Z + 1/(N:ℝ)^2) := by
  obtain ⟨R,k⟩ := s.frame
  obtain ⟨mx,bx⟩ := error_estimate (hr.slice t ht) hh hh' hn hb
  have hc := (common_constants hr.lower hr.upper hp hM).2.2.1
  have hi := (integrable_law_iff k.profile.toPositiveDensity).mpr s.test.reference
  refine ⟨√(firstAction (g t) (smooth h (u t))),?_⟩
  exact rate k s.test.obs s.smoothG s.smoothF s.test.velocity hi s.test.particle hK hw
    z.positive z.small hc s.tail s.hardy (z.elliptic _ k.profile) z.absorb mx
    (comparisonScale_pos _ _ _ _) bx (First.refFlux_eq hr hh hh' ht)

end FengWangKac.Sharp.Balance
