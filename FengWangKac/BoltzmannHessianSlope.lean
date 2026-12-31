import FengWangKac.BoltzmannHessianTouch

/-! # A one-sided integral comparison without measurable choices of frames -/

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

variable {u₀ : ℝ → Velocity → ℝ} {m₀ : Velocity → ℝ}

theorem excess_int (ht : t ∈ Icc 0 T) (hu : ∀ s ∈ Icc (0:ℝ) T, Integrable (u₀ s))
    (hf : Integrable f) (hs : s ∈ Icc 0 T) :
    Integrable (fun v => excess (fun r => u₀ r v) t (f v) s) :=
  ((((hu t ht).sub (hu s hs)).div_const (t-s)).sub hf).sup (integrable_zero _ _ _)

theorem excess_limit (ht : t ∈ Ioc 0 T) (hu : ∀ s ∈ Icc (0:ℝ) T, Integrable (u₀ s))
    (hf : Integrable f) (hi : Integrable m₀)
    (hh : ∀ v, Touch (fun r => u₀ r v) T t (f v) (m₀ v)) :
    Tendsto (fun s => ∫ v, excess (fun r => u₀ r v) t (f v) s) (𝓝[<] t) (𝓝 0) := by
  have he : Tendsto (fun s => ∫ v, excess (fun r => u₀ r v) t (f v) s)
      (𝓝[<] t) (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hi.abs.add hf.abs)
      (ae_of_all _ fun v => (hh v).limit ht)
    · filter_upwards [Ico_mem_nhdsLT ht.1] with s hs
      exact (excess_int (Ioc_subset_Icc_self ht) hu hf ⟨hs.1,hs.2.le.trans ht.2⟩).aestronglyMeasurable
    filter_upwards [Ico_mem_nhdsLT ht.1] with s hs
    exact ae_of_all _ (fun v => (hh v).le ht hs)
  rwa [integral_zero] at he

theorem contact (ht : t ∈ Ioc 0 T) (hu : ∀ s ∈ Icc (0:ℝ) T, Integrable (u₀ s))
    (hf : Expected volume f d) (hi : Integrable m₀)
    (hh : ∀ v, Touch (fun r => u₀ r v) T t (f v) (m₀ v))
    (hj : HasDerivWithinAt H ε (Icc 0 T) t)
    (hm : IsMaxOn (fun r => (∫ v, u₀ r v) - H r) (Icc 0 T) t) : ε ≤ d := by
  have hl := (excess_limit ht hu hf.integrable hi hh).const_add d
  rw [add_zero] at hl
  have hr : Ico 0 t ⊆ Icc (0:ℝ) T := fun _ h => ⟨h.1,h.2.le.trans ht.2⟩
  have hj' := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico (0:ℝ) t by simp)).mp
    (hj.mono hr)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hj'
  apply le_of_tendsto_of_tendsto hj' hl
  filter_upwards [Ico_mem_nhdsLT ht.1] with s hs
  have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.le.trans ht.2⟩
  have ht' := Ioc_subset_Icc_self ht
  have hi' := excess_int ht' hu hf.integrable hs'
  have hq := ((hu _ ht').sub (hu _ hs')).div_const (t-s)
  have h₁ : _root_.slope H t s ≤ ∫ v, (u₀ t v - u₀ s v)/(t-s) := by
    rw [slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub,integral_div,
      integral_sub (hu _ ht') (hu _ hs')]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hs.2).le
    have h₂ : (∫ v, u₀ s v) - H s ≤ (∫ v, u₀ t v) - H t := hm hs'
    linarith only [h₂]
  apply h₁.trans
  apply (integral_mono hq (hf.integrable.add hi') ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hf.integrable hi']
    exact add_le_add hf.le le_rfl
  intro v
  change (u₀ t v - u₀ s v)/(t-s) ≤ f v + max ((u₀ t v - u₀ s v)/(t-s) - f v) 0
  linarith only [le_max_left ((u₀ t v - u₀ s v)/(t-s) - f v) 0]

end Fisher.Hessian
end FengWangKac.Boltzmann
