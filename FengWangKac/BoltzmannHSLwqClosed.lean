import FengWangKac.BoltzmannHSLwpLimit

/-! # Closure of normalized particle Fisher bounds under strong limits -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {X₁ : ℕ → Configuration n → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

structure Converges (X : ℕ → Configuration n → ℝ) (F : Configuration n → ℝ) (I : ℝ) : Prop where
  levels : ∀ᶠ j in atTop, FisherLaw (X j) I
  integrable : Integrable F
  variation_limit : Tendsto (fun j => variation (X j) F) atTop (𝓝 0)

theorem Limit.converges (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z) (k : ℕ) (ht : 0 ≤ t) :
    Converges (fun j => block Z k (φ j) t) (U k t) I := by
  refine ⟨?_,hu.integrable k t ht,hu.point k ht⟩
  filter_upwards [large hu.strict k] with j hj
  exact hz.member hj.1 (Nat.le_of_succ_le hj.2) ht

theorem expect_compare (hf : Integrable F) (hg : Integrable G)
    (hh : Measurable H) (hm : ∀ V, ‖H V‖ ≤ M) :
    |expect F H - expect G H| ≤ M * variation F G := by
  rw [expect,expect,← integral_sub (hf.bdd_mul hh.aestronglyMeasurable ⟨_,hm⟩)
    (hg.bdd_mul hh.aestronglyMeasurable ⟨_,hm⟩),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hf.sub hg).abs.const_mul M) ?_).trans_eq
    (integral_const_mul _ _)
  filter_upwards with V
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (F V-G V)]
  exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)

theorem Converges.test (h : Converges X₁ F I) (hh : Measurable H) (hm : ∀ V, ‖H V‖ ≤ M) :
    Tendsto (fun j => expect (X₁ j) H) atTop (𝓝 (expect F H)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := h.variation_limit.const_mul M
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [h.levels] with j hj
  rw [Real.dist_eq]
  exact expect_compare hj.integrable h.integrable hh hm

theorem Converges.selected (h : Converges X₁ F I) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ V ∂volume, Tendsto (fun j => X₁ (ψ j) V) atTop (𝓝 (F V)) := by
  have ht : Tendsto (fun j => embed (X₁ j)) atTop (𝓝 (embed F)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine h.variation_limit.congr' ?_
    filter_upwards [h.levels] with j hj
    exact (dist_embed hj.integrable h.integrable).symm
  obtain ⟨ψ,hψ,hv⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hh : ∀ᵐ V ∂volume, ∀ j, Integrable (X₁ j) → embed (X₁ j) V = X₁ j V := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases hi : Integrable (X₁ j)
    · exact (embed_ae hi).mono fun _ hw _ => hw
    exact ae_of_all _ fun _ hh => False.elim (hi hh)
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hv,hh,embed_ae h.integrable] with V hV hh' hv'
  rw [← hv']
  refine hV.congr' ?_
  filter_upwards [hψ.tendsto_atTop.eventually h.levels] with j hj
  exact hh' _ hj.integrable

theorem Converges.closed (h : Converges X₁ F I) : FisherLaw F I := by
  obtain ⟨ψ,hψ,hv⟩ := h.selected
  obtain ⟨_,hq⟩ := h.levels.exists
  refine ⟨h.integrable,?_,?_,hq.level,?_⟩
  · have hp : ∀ᵐ V ∂volume, ∀ j, FisherLaw (X₁ j) I → 0 ≤ X₁ j V := by
      refine ae_all_iff.mpr fun j => ?_
      by_cases hi : FisherLaw (X₁ j) I
      · exact hi.nonneg.mono fun _ hw _ => hw
      exact ae_of_all _ fun _ hh => False.elim (hi hh)
    filter_upwards [hv,hp] with V hV hP
    exact ge_of_tendsto hV ((hψ.tendsto_atTop.eventually h.levels).mono fun j hj => hP _ hj)
  · have ht := h.test (H := fun _ => 1) measurable_const (M := 1) (fun _ => by simp)
    simp only [expect,one_mul] at ht
    exact tendsto_nhds_unique (ht.congr' (h.levels.mono fun _ hj => hj.mass)) tendsto_const_nhds
  intro i Y hy hk
  have hd := continuous_particleDivergence hy i
  have hs := hy.continuous.norm.pow 2
  obtain ⟨A,hA⟩ := (compact_div_one hk i).exists_bound_of_continuous hd
  obtain ⟨B,hB⟩ := (compact_sq_norm hk).exists_bound_of_continuous hs
  exact le_of_tendsto_of_tendsto (h.test hd.measurable hA).abs
    ((h.test hs.measurable hB).sqrt.const_mul I)
    (h.levels.mono fun _ hj => hj.fisher i Y hy hk)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
