import FengWangKac.BoltzmannCapMassTail

/-! # A lower estimate for the exterior contribution under a truncated potential bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

theorem outer_integral (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hr : 0 < r) (hL : 4 ≤ L) (hx : AtPeak f r x)
    (he : κ = -(γ+ν₀)) (hp : Expected volume (outer f x κ (L*r)) P) :
    r^ν₀ * -drift b γ f x r (localPairs x L r)ᶜ ≤
      128*tailCost γ ν₀ G * P * sample (cap r) f x := by
  have hi' := hf.integrable.indicator (show MeasurableSet (closedBall x r) from
    measurableSet_closedBall)
  have hj := ((secondary_int hi).indicator (local_meas x L r).compl).neg
  have h := integral_mono (hj.const_mul (r^ν₀))
    ((hi'.mul_prod hp.integrable).const_mul (tailCost γ ν₀ G))
    (outer_test hf hb hγ hν hr hL he)
  simp only [Pi.neg_apply] at h
  rw [integral_const_mul,integral_neg,integral_indicator (local_meas _ _ _).compl,
    integral_const_mul,Measure.volume_eq_prod,integral_prod_mul,
    integral_indicator measurableSet_closedBall] at h
  have hc := cap_cover hf hr le_rfl hx x
  rw [one_mul,one_pow,mul_one] at hc
  have hG := zero_le_one.trans hb.size
  have ht : 0 ≤ tailCost γ ν₀ G := by unfold tailCost; positivity
  have hl := mul_le_mul hc hp.le (integral_nonneg (outer_nonneg hf x κ (L*r)))
    (mul_nonneg (by norm_num) (cap_nonneg hf _ _))
  refine h.trans ((mul_le_mul_of_nonneg_left hl ht).trans_eq ?_)
  ring

def motion (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (r : ℝ) :=
  ∫ e, test f x r e ∂(full b γ).law

theorem split_motion (hi : Integrable (test f x r) (full b γ).law) (L : ℝ) :
    motion b γ f x r = drift b γ f x r (localPairs x L r) +
      drift b γ f x r (localPairs x L r)ᶜ := by
  rw [← drift_add hi (local_meas x L r).compl disjoint_compl_right,union_compl_self,
    drift_eq hi MeasurableSet.univ,preimage_univ,setIntegral_univ]
  rfl

theorem far_eq (hi : Integrable (test f x r) (full b γ).law) (L : ℝ) :
    drift b γ f x r (localPairs x L r)ᶜ =
      ∫ e in {e : Event | L*r < ‖x-e.1.2‖}, test f x r e ∂(full b γ).law := by
  rw [drift_eq hi (local_meas _ _ _).compl]
  have he : (Prod.fst : Event → Pair) ⁻¹' (localPairs x L r)ᶜ =
      {e : Event | L*r < ‖x-e.1.2‖} := by
    ext e
    exact not_le (a := ‖x-e.1.2‖) (b := L*r)
  rw [he]

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
