import FengWangKac.BoltzmannHSEaeCover

/-! # A truncated quadratic test and comparison of masses -/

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

/-- The quadratic part tests an additive collision invariant. -/
def cap (r : ℝ) (z : Velocity) : ℝ := max 0 (1-‖z‖^2/r^2)

theorem cap_mem (r : ℝ) (v : Velocity) : cap r v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem cap_zero (hr : 0 < r) (hv : r ≤ ‖v‖) : cap r v = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity : 0 < r^2)).mpr
    (pow_le_pow_left₀ hr.le hv 2)))

theorem cap_inside (hr : 0 < r) (hv : ‖v‖ ≤ r) :
    cap r v = 1-‖v‖^2/r^2 :=
  max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity : 0 < r^2)).mpr
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)))

theorem cap_mono (hr : 0 < r) (hs : r ≤ s) (v : Velocity) : cap r v ≤ cap s v :=
  max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hr.le hs 2)) _)

theorem cone_le_cap (hr : 0 < r) (v : Velocity) : cone r v ≤ cap r v := by
  rcases le_total r ‖v‖ with h|h
  · exact (cone_zero hr h).trans_le (cap_mem _ _).1
  apply max_le_max le_rfl
  apply sub_le_sub_left
  rw [← div_pow]
  exact pow_le_of_le_one (by positivity) ((div_le_one hr).mpr h) (by norm_num)

theorem cap_shift (hr : 0 < r) (v w : Velocity) :
    cap r v ≤ cap r w + 2*‖v-w‖/r := by
  rcases le_total r ‖v‖ with hv|hv
  · exact (cap_zero hr hv).trans_le (add_nonneg (cap_mem _ _).1 (by positivity))
  rw [cap_inside hr hv]
  have hn := (abs_le.mp (abs_norm_sub_norm_le v w)).1
  rcases le_total r ‖w‖ with hw|hw
  · rw [cap_zero hr hw]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show r-‖v‖ ≤ ‖v-w‖ by linarith) hr.le,
      sq_nonneg (r-‖v‖)]
  rw [cap_inside hr hw]
  field_simp
  nlinarith [mul_le_mul (show ‖w‖-‖v‖ ≤ ‖v-w‖ by linarith)
    (show ‖w‖+‖v‖ ≤ 2*r by linarith) (by positivity) (norm_nonneg _)]

theorem probe_cap (hr : 0 < r) : Probe r (cap r) := by
  refine ⟨hr,fun v => (abs_of_nonneg (cap_mem r v).1).trans_le (cap_mem r v).2,
    fun v w => ?_,fun _ h => cap_zero hr (by linarith)⟩
  have h := cap_shift hr w v
  rw [norm_sub_rev w] at h
  exact abs_le.mpr ⟨by linarith,by linarith [cap_shift hr v w]⟩

theorem cap_nonneg (hf : Density f) (r : ℝ) (x : Velocity) :
    0 ≤ sample (cap r) f x :=
  integral_nonneg fun _ => mul_nonneg (cap_mem _ _).1 (hf.nonneg _)

def AtPeak (f : Velocity → ℝ) (r : ℝ) (x : Velocity) :=
  ∀ y, sample (cap r) f y ≤ sample (cap r) f x

theorem cap_cover (hf : Density f) (hr : 0 < r) (hL : 1 ≤ L) (hx : AtPeak f r x)
    (y : Velocity) :
    (∫ v in closedBall y (L*r), f v) ≤ 128*L^3*sample (cap r) f x := by
  rw [← one_mul (∫ v in closedBall y (L*r), f v)]
  refine cover hf hr hL zero_le_one fun z _ => ?_
  rw [one_mul]
  exact (integral_mono ((probe_cone hr).int hf z) ((probe_cap hr).int hf z)
    fun v => mul_le_mul_of_nonneg_right (cone_le_cap hr _) (hf.nonneg v)).trans (hx z)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
