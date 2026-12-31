import FengWangKac.BoltzmannHSLwwCost

/-! # Lower semicontinuity of weak conditional Fisher information -/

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

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

/-- Unnormalized sections with an integrable budget for the quadratic dual test. -/
def MeanCost (μ : Measure Ω) (R : Ω → Velocity → ℝ) (K : ℝ) : Prop :=
  ∃ J : Ω → ℝ, Measurable J ∧ Expected μ J K ∧
    ∀ᵐ x ∂μ, 0 ≤ J x ∧ OneCost (R x) (J x)

theorem MeanCost.limit (hi : ∀ n, ∀ᵐ x ∂μ, Integrable (S₁ n x))
    (hf : ∀ᵐ x ∂μ, Integrable (R₁ x))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => velocityL1 (S₁ n x) (R₁ x)) atTop (𝓝 0))
    (hc : ∀ n, MeanCost μ (S₁ n) K) : MeanCost μ R₁ K := by
  choose J hm he hb using hc
  have hn (n : ℕ) : 0 ≤ᵐ[μ] J n := (hb n).mono fun _ h => h.1
  have hK : 0 ≤ K := (integral_nonneg_of_ae (hn 0)).trans (he 0).le
  let L x := liminf (fun n => ENNReal.ofReal (J n x)) atTop
  have hL : Measurable L := by
    simp only [L,liminf_eq_iSup_iInf_of_nat]
    exact Measurable.iSup fun _ => Measurable.iInf fun n =>
      Measurable.iInf fun _ => (hm n).ennreal_ofReal
  have hu : (∫⁻ x, L x ∂μ) ≤ ENNReal.ofReal K :=
    (KacDiagonal.fatou_bound (fun n => (he n).integrable) hn).trans
      (liminf_le_of_frequently_le
        ((Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (he n).le).frequently))
  have hf' := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  have ht := ae_lt_top hL hf'
  refine ⟨fun x => (L x).toReal,hL.ennreal_toReal,
    ⟨integrable_toReal_of_lintegral_ne_top hL.aemeasurable hf',?_⟩,?_⟩
  · rw [integral_toReal hL.aemeasurable ht]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hK)
  filter_upwards [ht,hf,hl,ae_all_iff.mpr hi,ae_all_iff.mpr hb] with x hx hd ht hi hb
  refine ⟨ENNReal.toReal_nonneg,OneCost.limit hi hd ht
    (j := fun n => J n x) (fun n => (hb n).2) ?_ ENNReal.toReal_nonneg⟩
  rw [ENNReal.ofReal_toReal hx.ne]

theorem extract_sections [SFinite μ]
    (hi : ∀ n, Integrable (Function.uncurry (S₁ n)) (μ.prod volume))
    (hf : Integrable (Function.uncurry R₁) (μ.prod volume))
    (ht : Tendsto (fun n => ∫ p, |S₁ n p.1 p.2 - R₁ p.1 p.2| ∂μ.prod volume) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => velocityL1 (S₁ (φ n) x) (R₁ x)) atTop (𝓝 0) := by
  let D n x := velocityL1 (S₁ n x) (R₁ x)
  have hD (n : ℕ) : Integrable (D n) μ := ((hi n).sub hf).abs.integral_prod_left
  have he (n : ℕ) :
      eLpNorm (D n - (0 : Ω → ℝ)) 1 μ =
        ENNReal.ofReal (∫ p, |S₁ n p.1 p.2 - R₁ p.1 p.2| ∂μ.prod volume) := by
    rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hD n),
      integral_prod (fun p => |S₁ n p.1 p.2 - R₁ p.1 p.2|) ((hi n).sub hf).abs]
    exact congrArg ENNReal.ofReal (integral_congr_ae
      (ae_of_all _ fun x => Real.norm_of_nonneg (show 0 ≤ D n x from integral_nonneg
        fun _ => abs_nonneg _)))
  have hh : TendstoInMeasure μ D atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n => (hD n).aestronglyMeasurable) aestronglyMeasurable_zero ?_
    simp_rw [he]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  exact hh.exists_seq_tendsto_ae

theorem MeanCost.closed [SFinite μ]
    (hi : ∀ n, Integrable (Function.uncurry (S₁ n)) (μ.prod volume))
    (hf : Integrable (Function.uncurry R₁) (μ.prod volume))
    (ht : Tendsto (fun n => ∫ p, |S₁ n p.1 p.2 - R₁ p.1 p.2| ∂μ.prod volume) atTop (𝓝 0))
    (hc : ∀ n, MeanCost μ (S₁ n) K) : MeanCost μ R₁ K := by
  obtain ⟨φ,_,hφ⟩ := extract_sections hi hf ht
  exact MeanCost.limit (fun n => (hi (φ n)).prod_right_ae)
    hf.prod_right_ae hφ (fun n => hc (φ n))

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
