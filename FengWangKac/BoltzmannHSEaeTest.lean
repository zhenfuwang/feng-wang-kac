import FengWangKac.BoltzmannHSEadTrace

/-! # Localized mass probes and moving two-point tests -/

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

def localizer (X : ℝ) (x : Velocity) := max 0 (min 1 (X-‖x‖))

theorem loc_mem (X : ℝ) (x : Velocity) : localizer X x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem loc_zero (hx : X ≤ ‖x‖) : localizer X x = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))

theorem loc_one (hx : ‖x‖ ≤ X-1) : localizer X x = 1 := by
  rw [localizer,min_eq_left (by linarith : 1 ≤ X-‖x‖),max_eq_right zero_le_one]

theorem loc_shift (X : ℝ) (x y : Velocity) :
    localizer X x ≤ localizer X y + ‖x-y‖ := by
  have hp := norm_nonneg (x-y)
  have hn := (abs_le.mp (abs_norm_sub_norm_le x y)).1
  unfold localizer
  apply max_le
  · exact add_nonneg (le_max_left _ _) hp
  have he : min 1 (X-‖x‖) ≤ min 1 (X-‖y‖) + ‖x-y‖ := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  exact he.trans (add_le_add (le_max_right _ _) le_rfl)

theorem loc_cont (X : ℝ) : Continuous (localizer X) := by unfold localizer; fun_prop

def cone (r : ℝ) (v : Velocity) := max 0 (1-‖v‖/r)

theorem cone_mem (hr : 0 < r) (v : Velocity) : cone r v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem cone_zero (hr : 0 < r) (hx : r ≤ ‖v‖) : cone r v = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr hx))

theorem cone_lower (hr : 0 < r) (hv : 2*‖v‖ ≤ r) : 1/2 ≤ cone r v := by
  apply le_max_of_le_right
  have hh : ‖v‖/r ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
  linarith

theorem cone_shift (hr : 0 < r) (v w : Velocity) :
    cone r v ≤ cone r w + ‖v-w‖/r := by
  have hp := (cone_mem hr w).1
  have hn := (abs_le.mp (abs_norm_sub_norm_le v w)).1
  apply max_le (add_nonneg hp (by positivity))
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  have he := div_le_div_of_nonneg_right (show ‖w‖ ≤ ‖v‖+‖v-w‖ by linarith) hr.le
  rw [add_div] at he
  linarith

theorem cone_lip (hr : 0 < r) (v w : Velocity) :
    |cone r v-cone r w| ≤ ‖v-w‖/r := by
  have h₁ := cone_shift hr v w
  have h₂ := cone_shift hr w v
  rw [norm_sub_rev w] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure Probe (r : ℝ) (ψ : Velocity → ℝ) : Prop where
  radius : 0 < r
  bound : ∀ v, |ψ v| ≤ 1
  lip : ∀ v w, |ψ v-ψ w| ≤ 2*‖v-w‖/r
  zero : ∀ v, 2*r ≤ ‖v‖ → ψ v = 0

theorem Probe.cont (h : Probe r ψ) : Continuous ψ := by
  have hr := h.radius
  apply LipschitzWith.continuous (K := ⟨2/r,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [Real.dist_eq,dist_eq_norm]
  exact (h.lip v w).trans_eq (by change _ = 2/r*_; ring)

theorem probe_cone (hr : 0 < r) : Probe r (cone r) := by
  refine ⟨hr,fun v => ?_,fun v w => ?_,fun v hv => cone_zero hr (by linarith)⟩
  · rw [abs_of_nonneg (cone_mem hr v).1]
    exact (cone_mem hr v).2
  exact (cone_lip hr v w).trans (div_le_div_of_nonneg_right (by linarith [norm_nonneg (v-w)]) hr.le)

def gap (r : ℝ) (h : Velocity) (v : Velocity) := cone r v - cone r (v-h)

theorem probe_gap (hr : 0 < r) (hh : ‖h‖ ≤ r) : Probe r (gap r h) := by
  refine ⟨hr,fun v => ?_,fun v w => ?_,fun v hv => ?_⟩
  · have hv := cone_mem hr v
    have hx := cone_mem hr (v-h)
    exact abs_le.mpr ⟨by unfold gap; linarith [hv.1,hx.2],by unfold gap; linarith [hv.2,hx.1]⟩
  · rw [gap,gap,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add (cone_lip hr _ _) (cone_lip hr _ _)).trans_eq ?_)
    rw [sub_sub_sub_cancel_right]
    ring
  rw [gap,cone_zero hr (by linarith : r ≤ ‖v‖),
    cone_zero hr ((le_trans (by linarith : r ≤ ‖v‖-‖h‖) (norm_sub_norm_le v h))),sub_self]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
