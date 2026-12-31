import FengWangKac.BoltzmannHSEcoLower
import FengWangKac.BoltzmannCapMassDerivative

/-! # The cap maximum seen from a prescribed center -/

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
def shadow (n : ℕ) (r : ℝ) (y : Velocity) (f : Velocity → ℝ) :=
  sSup (range (focus n r y f))

theorem LocalPeak.eq (hx : LocalPeak n r y f x) : shadow n r y f = focus n r y f x :=
  (show IsGreatest (range (focus n r y f)) (focus n r y f x) from
    ⟨mem_range_self _,by rintro _ ⟨z,rfl⟩; exact hx z⟩).csSup_eq

theorem focus_nonneg (hf : Density f) (hr : 0 < r) (n : ℕ) (x y : Velocity) :
    0 ≤ focus n r y f x :=
  mul_nonneg (shade_pos hr n x y).le (CapMass.cap_nonneg hf _ _)

theorem focus_le (hf : Density f) (hr : 0 < r) (n : ℕ) (x y : Velocity) :
    focus n r y f x ≤ shade n r y x :=
  mul_le_of_le_one_right (shade_pos hr _ _ _).le
    ((le_abs_self _).trans (sample_unit hf (probe_cap hr) x))

theorem focus_cont (hf : Density f) (hr : 0 < r) (n : ℕ) (y : Velocity) :
    Continuous (focus n r y f) := by
  have hh : Continuous fun z => square r (z-y) := by unfold square; fun_prop
  exact ((continuous_const.div hh (fun z => (square_pos hr _).ne')).pow n).mul
    ((probe_cap hr).sample_cont hf)

theorem shade_decay (hr : 0 < r) (hn : 1 ≤ n) (x y : Velocity) :
    shade n r y x * ‖x-y‖ ≤ r := by
  have hp : 0 < r^2/square r (x-y) := div_pos (by positivity) (square_pos hr _)
  refine (mul_le_mul_of_nonneg_right (pow_le_of_le_one hp.le
    ((div_le_one (square_pos hr _)).mpr (le_add_of_nonneg_right (sq_nonneg _))) (Nat.ne_of_gt hn))
    (norm_nonneg _)).trans ?_
  have hx := square_pos hr (x-y)
  field_simp
  unfold square
  nlinarith [sq_nonneg (r-‖x-y‖)]

theorem attained (hf : Density f) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    ∃ x, LocalPeak n r y f x := by
  let W := focus n r y f
  by_cases h : ∃ z, 0 < W z
  · obtain ⟨z,hz⟩ := h
    let R := max ‖z-y‖ (r/W z)
    have hz' : z ∈ closedBall y R := by
      rw [mem_closedBall,dist_eq_norm]
      exact le_max_left _ _
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall y R).exists_isMaxOn ⟨z,hz'⟩
      (focus_cont hf hr n y).continuousOn
    refine ⟨x,fun v => ?_⟩
    by_cases hv : ‖v-y‖ ≤ R
    · exact hx (mem_closedBall.mpr (by rwa [dist_eq_norm]))
    have h₁ := (div_le_iff₀ hz).mp ((le_max_right ‖z-y‖ (r/W z)).trans (le_of_not_ge hv))
    have hv' : 0 < ‖v-y‖ := lt_of_le_of_lt
      ((norm_nonneg _).trans (le_max_left _ _)) (lt_of_not_ge hv)
    refine (focus_le hf hr n v y).trans (le_trans ?_ (hx hz'))
    exact le_of_mul_le_mul_right ((shade_decay hr hn v y).trans
      (h₁.trans_eq (mul_comm _ _))) hv'
  push_neg at h
  exact ⟨0,fun z => (h z).trans (focus_nonneg hf hr n 0 y)⟩

theorem focus_bound (hf : Density f) (hr : 0 < r) (hn : 1 ≤ n) (x y : Velocity) :
    focus n r y f x ≤ shadow n r y f := by
  obtain ⟨z,hz⟩ := attained hf hr hn y
  exact (hz x).trans_eq hz.eq.symm

theorem cap_bound (hf : Density f) (hr : 0 < r) (hn : 1 ≤ n) (y : Velocity) :
    sample (CapMass.cap r) f y ≤ shadow n r y f := by
  simpa only [focus,shade_self hr,one_mul] using focus_bound hf hr hn y y

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
