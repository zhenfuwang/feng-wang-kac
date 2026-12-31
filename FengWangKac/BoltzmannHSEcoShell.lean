import FengWangKac.BoltzmannHSEcoDifference

/-! # Boundary control at a maximum of the localized probe -/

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
structure Tilt (n : ℕ) (H : ℝ) : Prop where
  size : 1 ≤ H
  bill : (2+2*128^2:ℝ)^n ≤ H
  curvature : ∀ r > (0:ℝ), ∀ h : Velocity, ‖h‖ ≤ 8*r → ∀ x : Velocity,
      (square r (x-h)/square r x)^n + (square r (x+h)/square r x)^n - 2 ≤ H*(‖h‖/r)^2

theorem tilt (n : ℕ) : ∃ H, Tilt n H := by
  obtain ⟨C,hc,h⟩ := doubled n
  refine ⟨max C _,hc.trans (le_max_left _ _),le_max_right _ _,?_⟩
  exact fun r hr z hz x => (h r hr z hz x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

theorem Tilt.cover (h : Tilt n H) (hf : Density f) (hr : 0 < r) (hx : LocalPeak n r y f x)
    (hL : L ∈ Icc (1:ℝ) 64) :
    (∫ v in closedBall x (L*r), f v) ≤ 128*L^3*(H*sample (CapMass.cap r) f x) := by
  rw [← one_mul (∫ v in closedBall x (L*r), f v)]
  refine LocalMass.cover hf hr hL.1 zero_le_one fun z hz => ?_
  rw [mem_closedBall,dist_eq_norm] at hz
  rw [one_mul]
  have hz' : ‖z-x‖ ≤ 128*r := hz.trans (mul_le_mul_of_nonneg_right
    (show 2*L ≤ 128 by linarith [hL.2]) hr.le)
  refine (integral_mono ((probe_cone hr).int hf z) ((probe_cap hr).int hf z)
    (fun v => mul_le_mul_of_nonneg_right (cone_le_cap hr _) (hf.nonneg v))).trans
    ((hx.shift hr z).trans (mul_le_mul_of_nonneg_right ?_ (CapMass.cap_nonneg hf r x)))
  exact (pow_le_pow_left₀ (div_nonneg (square_pos hr _).le (square_pos hr _).le)
    (square_ratio hr hz' y) _).trans h.bill

theorem Tilt.change_int (h : Tilt n H) (hf : Density f) (hr : 0 < r)
    (hx : LocalPeak n r y f x) (hs : 0 < s) (hsr : s ≤ r/2) (i : Fin 3) :
    Expected volume (fun v => CapMass.change r s i (v-x)*f v)
      (256*s^2*(H*sample (CapMass.cap r) f x)) := by
  have hi := (probe_cap hr).int hf
  have he : (fun v => CapMass.change r s i (v-x)*f v) =
      (fun v => r^2*((CapMass.cap r (v-(x-CapMass.step s i))*f v+CapMass.cap r (v-(x+CapMass.step s i))*f v)-
        2*(CapMass.cap r (v-x)*f v))) := by
    funext v
    rw [CapMass.change,show v-(x-CapMass.step s i) = v-x+CapMass.step s i by abel,
      show v-(x+CapMass.step s i) = v-x-CapMass.step s i by abel]
    ring
  rw [he]
  refine ⟨(((hi _).add (hi _)).sub ((hi _).const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub ((hi _).add'' (hi _)) ((hi _).const_mul _),
    integral_add (hi _) (hi _),integral_const_mul]

  have hi' : ‖CapMass.step s i‖ ≤ 8*r := by
    nlinarith [step_sq s i,pow_le_pow_left₀ hs.le hsr 2]
  have hc := h.curvature r hr _ hi' (x-y)
  rw [show x-y-CapMass.step s i = x-CapMass.step s i-y by abel,
    show x-y+CapMass.step s i = x+CapMass.step s i-y by abel,div_pow ‖CapMass.step s i‖,step_sq] at hc
  have he := (add_le_add (hx.shift hr (x-CapMass.step s i)) (hx.shift hr (x+CapMass.step s i)))
  refine (mul_le_mul_of_nonneg_left (sub_le_sub he (le_refl (2*sample (CapMass.cap r) f x))) (sq_nonneg r)).trans ?_
  rw [← add_mul,← sub_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    (CapMass.cap_nonneg hf r x)).trans_eq ?_
  field_simp

theorem Tilt.shell_mass (h₀ : Tilt n H) (hf : Density f) (hr : 0 < r) (hx : LocalPeak n r y f x)
    (hs : 0 < s) (hsr : s ≤ r/2) :
    (∫ v in CapMass.shell x r s, f v) ≤ 1572864*(s/r)*(2*H*sample (CapMass.cap r) f x) := by
  have hi := h₀.change_int hf hr hx hs hsr
  have hj := hf.integrable.indicator (shell_meas x r s)
  have hk := hf.integrable.indicator (show MeasurableSet (closedBall x (2*r)) from
    measurableSet_closedBall)
  have hh := Expected.sum (u := fun i v => CapMass.change r s i (v-x)*f v) (b := fun _ => 256*s^2*(H*sample (CapMass.cap r) f x))
    Finset.univ fun i _ => hi i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  have h := integral_mono (hj.const_mul (r*s)) (hh.integrable.add'' (hk.const_mul (1536*s^2)))
    (fun v => by
      have he := mul_le_mul_of_nonneg_right (shell_indicator hr hs hsr x v) (hf.nonneg v)
      have e (a : ℝ) (E : Set Velocity) : E.indicator (fun _ => a) v * f v =
          a * E.indicator f v := by by_cases hv : v ∈ E <;> simp [hv]
      rwa [add_mul,Finset.sum_mul,e,e] at he)
  rw [integral_const_mul,integral_indicator (shell_meas _ _ _),
    integral_add hh.integrable (hk.const_mul _),integral_const_mul,
    integral_indicator measurableSet_closedBall] at h
  have hn := hh.le
  apply le_of_mul_le_mul_left _ (show 0 < r*s by positivity)
  refine h.trans ?_
  have he := mul_le_mul_of_nonneg_left (h₀.cover hf hr hx (L := 2) ⟨by norm_num,by norm_num⟩)
    (show 0 ≤ 1536*s^2 by positivity)
  have hH := h₀.size
  have hn' := CapMass.cap_nonneg hf r x
  field_simp
  linarith only [hn,he,show 0 ≤ H*sample (CapMass.cap r) f x*s^2 by positivity]

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
