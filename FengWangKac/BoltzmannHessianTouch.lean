import FengWangKac.BoltzmannHessianLinear

/-! # Left slopes controlled by fixed lower tests at a single time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

/-- A touching test can be chosen pointwise. No measurable choice of a
maximizing frame over the velocity space is required. -/
def Touch (H : ℝ → ℝ) (T t W M : ℝ) : Prop :=
  ∃ J J' : ℝ → ℝ, J t = H t ∧ (∀ r ∈ Icc 0 T, J r ≤ H r) ∧
    (∀ r ∈ Icc 0 T, HasDerivWithinAt J (J' r) (Icc 0 T) r) ∧
    (∀ r ∈ Icc 0 T, |J' r| ≤ M) ∧ J' t ≤ W

def excess (H : ℝ → ℝ) (t w s : ℝ) := max ((H t - H s)/(t-s) - w) 0

theorem Touch.le (h : Touch H T t X M) (ht : t ∈ Ioc 0 T) (hs : s ∈ Ico 0 t) :
    ‖excess H t X s‖ ≤ |M| + |X| := by
  obtain ⟨J,J',he,hl,hd,hm,_⟩ := h
  have hr : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.le.trans ht.2⟩
  have hi := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun r h => (Real.norm_eq_abs _).le.trans (hm r h)) hr (Ioc_subset_Icc_self ht)
  have hp := sub_pos.mpr hs.2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp] at hi
  have hh : (H t-H s)/(t-s) ≤ M := by
    apply (div_le_iff₀ hp).mpr
    rw [← he]
    exact (sub_le_sub_left (hl _ hr) _).trans ((le_abs_self _).trans hi)
  rw [Real.norm_eq_abs,excess,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith only [hh,le_abs_self M,neg_le_abs X]) (by positivity)

theorem Touch.limit (h : Touch H T t X M) (ht : t ∈ Ioc 0 T) :
    Tendsto (excess H t X) (𝓝[<] t) (𝓝 0) := by
  obtain ⟨J,J',he,hl,hd,_,hW⟩ := h
  have hr : Ico 0 t ⊆ Icc (0:ℝ) T := fun _ h => ⟨h.1,h.2.le.trans ht.2⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico (0:ℝ) t by simp)).mp
    ((hd t (Ioc_subset_Icc_self ht)).mono hr)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hh
  have hi := (hh.sub_const X).max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_right (sub_nonpos.mpr hW)] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall fun _ => le_max_right _ _) ?_
  filter_upwards [Ico_mem_nhdsLT ht.1] with s hs
  simp only [excess,slope_def_field]
  rw [← neg_div_neg_eq (J s - J t) (s-t),neg_sub,neg_sub,he]
  exact max_le_max (sub_le_sub (div_le_div_of_nonneg_right
    (sub_le_sub_left (hl s (hr hs)) _) (sub_pos.mpr hs.2).le) le_rfl) le_rfl

end Fisher.Hessian
end FengWangKac.Boltzmann
