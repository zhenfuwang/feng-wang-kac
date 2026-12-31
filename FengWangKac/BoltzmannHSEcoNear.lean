import FengWangKac.BoltzmannHSEcoShell

/-! # Quadratic near velocity error for a polynomially localized contact -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
theorem Tilt.paid (h : Tilt n H) (hf : Density f) (hr : 0 < r)
    (hx : LocalPeak n r y f x) (hL : L ∈ Icc (1:ℝ) 64) :
    (∫ v in closedBall x (L*r), f v) ≤ 128*L^3*(2*H*sample (CapMass.cap r) f x) := by
  have hH := h.size
  have hz := CapMass.cap_nonneg hf r x
  have hl := hL.1
  exact (h.cover hf hr hx hL).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith : H ≤ 2*H) hz) (by positivity))

theorem Tilt.band_scale (h₀ : Tilt n H) (hi : Integrable (CapMass.test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hx : LocalPeak n r y f x)
    (hr : 0 < r) (ht : t ∈ Ioc (0:ℝ) 1) :
    |CapMass.drift b γ f x r (CapMass.slow (t*r/4)) - CapMass.drift b γ f x r (CapMass.slow (t/2*r/4))| ≤
      CapMass.shellCost γ G*r^γ*(2*H*sample (CapMass.cap r) f x) ^ 2 * t^(γ+3) := by
  have ht' := ht.1
  have hd : 0 < t*r/4 := by positivity
  have hG := zero_lt_one.trans_le hb.size
  rw [show t/2*r/4 = t*r/4/2 by ring,CapMass.difference_eq hi hd]
  have hh := h₀.shell_mass hf hr hx (mul_pos (by norm_num : (0:ℝ)<2) hd)
    (by linarith only [mul_le_mul_of_nonneg_right ht.2 hr.le])
  refine (CapMass.band_bound hi hf hb hγ hr hd).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg hf.nonneg) hh 2) (by positivity)).trans_eq ?_)
  rw [CapMass.shellCost,show t*r/4/2 = 1/8*t*r by ring,
    Real.mul_rpow (by positivity) hr.le,Real.mul_rpow (by positivity) ht'.le,
    show γ+3 = (γ+1)+2 by ring,Real.rpow_add ht' (γ+1) 2,Real.rpow_two,Real.rpow_add_one hr.ne']
  field_simp
  ring

theorem Tilt.slow_bound (h₀ : Tilt n H) (hi : Integrable (CapMass.test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hx : LocalPeak n r y f x)
    (hr : 0 < r) :
    |CapMass.drift b γ f x r (CapMass.slow (r/4))| ≤ CapMass.slowCost γ G*r^γ*(2*H*sample (CapMass.cap r) f x) ^ 2 := by
  have ht := Appendix.ClassicalUpgrade.HigherOrder.recover (right_mem_Ioc.mpr zero_lt_one) (show 0 < γ+3 by linarith [hγ.1])
    (CapMass.drift_zero hi) (fun _ hp => h₀.band_scale hi hf hb hγ hx hr hp)
  rw [one_mul,sub_zero,Real.one_rpow,mul_one] at ht
  exact ht.trans_eq (by unfold CapMass.slowCost Appendix.ClassicalUpgrade.HigherOrder.series; ring)

theorem Tilt.local_bound (h₀ : Tilt n H) (hi : Integrable (CapMass.test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hx : LocalPeak n r y f x)
    (hr : 0 < r) (hL : 4 ≤ L) (hu : L ≤ 4) :
    |CapMass.drift b γ f x r (CapMass.localPairs x L r)| ≤
      CapMass.nearCost γ G * L^6 * r^γ * (2*H*sample (CapMass.cap r) f x) ^ 2 := by
  have hG := zero_le_one.trans hb.size
  have hL' : 1 ≤ L := by linarith
  rw [local_split hi hr hL]
  refine (abs_add_le _ _).trans ((add_le_add (h₀.slow_bound hi hf hb hγ hx hr)
    (CapMass.fast_bound hi hf hb hγ hr hL)).trans ?_)
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg hf.nonneg)
      (h₀.paid hf hr hx (L := 16*L) ⟨by linarith,by linarith⟩) 2)
    (show 0 ≤ (r/4)^(γ+1)/r * G by positivity)
  have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ hL' (n := 6))
    (mul_nonneg (mul_nonneg (CapMass.slowCost_nonneg hγ hG) (Real.rpow_nonneg hr.le γ))
      (sq_nonneg ((2*H*sample (CapMass.cap r) f x))))
  rw [one_mul] at hl
  refine (add_le_add hl hh).trans_eq ?_
  rw [show r/4 = 1/4*r by ring,Real.mul_rpow (by positivity) hr.le,
    Real.rpow_add_one hr.ne',CapMass.nearCost]
  field_simp

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
