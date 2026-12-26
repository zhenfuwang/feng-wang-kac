import FengWangKac.LandauNondivergence
import FengWangKac.OrderedInitial
import FengWangKac.HigherDiffusionTensor

/-!
# Higher diffusion estimates and the differential inequality for the Landau flow

We apply the logarithmic estimates of Proposition 2.6 to obtain a single
Gaussian envelope for the lower derivatives. This yields Lemmas 2.7 and
2.8 for every positive time with constants fixed by the initial parameters.
Both the equation and the conclusions use the convolved matrix itself.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Ordered Bernstein

/-- Bounds for each ordered derivative relative to the density, up to
the given order. The separate initial constants are allowed to vary with
the order. The conclusion includes the initial time. -/
theorem higher_density_estimates (a : InitialBounds) (m : ℕ) (hm : 0 < m) (L : ℕ → ℝ) :
    ∃ P > (0:ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ L k * bracket v ^ k) →
      ∀ t, 0 ≤ t → DensityBounds m P (u t) := by
  obtain ⟨B,hB,hb⟩ := higher_logarithmic_estimates_of_initial a m hm L
  obtain ⟨P,hP,hp⟩ := density_bounds m hB.le
  refine ⟨P,hP,?_⟩
  intro u σ hi h hs hu hj hl t ht
  have hpos := (h.upper_trace hi hs hu).pos t ht
  refine hp (u t) hpos ?_ (.of_tensor (hb u σ hi h hs hu hj hl t ht))
  rcases ht.eq_or_lt with rfl | ht
  · exact hj
  exact jets_of_smooth _ ((smooth_space hs ht).log fun v => (hpos v).ne')

/-- Time derivative minus the linear Landau operator evaluated at u. -/
def landauParabolic (u g : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  deriv (fun s => g s v) t - landauContraction (u t) (g t) v - 8 * π * u t v * g t v

/-- The sum of the quadratic forms of all order-m commuted gradients. -/
def landauHigherDissipation (m : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ I : Fin m → Fin 3, landauQuadratic f v (higherTheta f (orderedD I f) v)

/-- Lemmas 2.7 and 2.8 in coordinates. The first constant is common
to every diffusion derivative through order m. The second controls the
remainder in the differential inequality at order m. -/
theorem landau_higher_estimates (a : InitialBounds) (m : ℕ) (hm : 0 < m) (L : ℕ → ℝ) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ u, InitialDensity a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      Jets m (logDensity (u 0)) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k (u 0) v ≤ L k * bracket v ^ k) →
      ∀ t, 0 < t →
        (∀ k, 0 < k → k ≤ m → ∀ v, landauDerivativeNorm k (u t) v ≤ B / bracket v ^ (k+1)) ∧
        ∀ v, landauParabolic u (fun s x => orderedSquare m (u s) x / u s x) t v ≤
          -(landauHigherDissipation m (u t) v / u t v) +
          C * (orderedSquare m (u t) v / u t v / bracket v + bracket v ^ (2*m-1) * u t v) := by
  obtain ⟨P,hP,hp⟩ := higher_density_estimates a m hm L
  obtain ⟨l,hl,A,hA,G,hG,_,_,hg⟩ := LandauUpperTrace.uniform_estimates a
  obtain ⟨B,hB,hb⟩ := landau_higher_derivative m (mul_pos hP hA) hl
  obtain ⟨C,hC,hc⟩ := positive_order_inequality_of_gaussian m hm hl hA hG.le hP
  refine ⟨B,hB,C,hC,?_⟩
  intro u hi hu hs hn hj h₀ t ht
  obtain ⟨σ,h⟩ := hu.exists_frame
  have hd := hp u σ hi h hs hn hj h₀ t ht.le
  have hlow j (hj' : j < m) := hd.tuple j hj'.le
  obtain ⟨hf,hflux⟩ := hg u (h.upper_trace hi hs hn) t ht.le
  have hsm : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have hdata := HigherDiffusion.Data.of_relative hA hl hP hsm
    (fun v => (hf.pointwise_bounds hsm.continuous v).2) hlow
  refine ⟨hb hdata (h.factor t ht),?_⟩
  intro v
  have hq : ContDiff ℝ (1+1) (fun x => orderedSquare m (u t) x / u t x) :=
    ((Ordered.square_smooth m hsm).div hsm fun x => (hf.pos x).ne').of_le
      (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  have hineq := hc u σ h hs t ht hf hflux.gradient hlow v
  simp only [higherOperator, orderedDissipation, h.factor t ht] at hineq
  rw [landauParabolic,(hu.coefficient t ht v).contraction_eq hq (h.factor t ht v)]
  exact hineq

end FengWangKac
