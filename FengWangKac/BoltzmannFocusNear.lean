import FengWangKac.BoltzmannFocusCover

/-! # Near collisions at a localized peak with a larger observation scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

open CapMass

theorem returned (hf : Density f) (ha : 0 < a) (hs : 2*s ≤ a) (x : Velocity) :
    (∫ v in closedBall x s, f v) ≤ 2 * sample (CapMass.cap a) f x := by
  rw [sample,← integral_const_mul,← integral_indicator measurableSet_closedBall]
  refine integral_mono (hf.integrable.indicator measurableSet_closedBall)
    (((probe_cap ha).int hf x).const_mul _) ?_
  intro v
  dsimp only
  rw [← mul_assoc]
  by_cases hv : v ∈ closedBall x s
  · rw [indicator_of_mem hv]
    rw [mem_closedBall,dist_eq_norm] at hv
    refine le_mul_of_one_le_left (hf.nonneg _) ?_
    rw [CapMass.cap_inside ha (by linarith [norm_nonneg (v-x)])]
    have hn := pow_le_pow_left₀ (norm_nonneg (v-x)) (show ‖v-x‖ ≤ a/2 by linarith) 2
    field_simp
    nlinarith
  rw [indicator_of_notMem hv]
  exact mul_nonneg (mul_nonneg (by norm_num) (CapMass.cap_mem _ _).1) (hf.nonneg _)

theorem Watch.near (hw : Watch f x r R Q E U)
    (hi : Integrable (test f x r) (full b γ).law) (hf : Density f)
    (hb : Charges b ν₀ G) (hγ : VerySoft γ) (h₀ : Tilt n H)
    (hr : 0 < r) (hL : 4 ≤ L) (hR : 1 ≤ R) (hQ : 16*L ≤ Q)
    (hx : Peak n (Q*r) r y f x) :
    |CapMass.drift b γ f x r (localPairs x L r)| ≤
      CapMass.nearCost γ G * L^6 * r^γ * (2*H*E)^2 := by
  have hG := zero_le_one.trans hb.size
  have hH := h₀.size
  have hH' := zero_lt_one.trans_le hH
  have hL' : 1 ≤ L := by linarith
  have hq : 0 < Q := by linarith
  have hz := CapMass.cap_nonneg hf r x
  have h := hw.small hf hr hR hq
  have he := hz.trans h
  obtain ⟨z,hz'⟩ := hx.local_peak hf hr (le_mul_of_one_le_left hr.le (by linarith))
  have ht := hw.pay hf hr hR (by linarith : 1 ≤ 16*L) hQ
    (z := x) (by rw [sub_self,norm_zero]; positivity)
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left he (show 1 ≤ 2*H by linarith)) (by positivity))
  have hs := (h₀.slow_bound hi hf hb hγ hz' hr).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*H by positivity)) 2)
        (mul_nonneg (slowCost_nonneg hγ hG) (Real.rpow_nonneg hr.le γ)))
  rw [local_split hi hr hL]
  refine (abs_add_le _ _).trans ((add_le_add hs (fast_bound hi hf hb hγ hr hL)).trans ?_)
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg hf.nonneg) hh 2)
    (show 0 ≤ (r/4)^(γ+1)/r * G by positivity)
  have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ hL' (n := 6))
    (mul_nonneg (mul_nonneg (slowCost_nonneg hγ hG) (Real.rpow_nonneg hr.le γ))
      (sq_nonneg (2*H*E)))
  rw [one_mul] at hl
  refine (add_le_add hl hh').trans_eq ?_
  rw [show r/4 = 1/4*r by ring,Real.mul_rpow (by positivity) hr.le,
    Real.rpow_add_one hr.ne',CapMass.nearCost]
  field_simp

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
