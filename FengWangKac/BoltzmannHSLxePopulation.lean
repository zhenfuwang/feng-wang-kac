import FengWangKac.BoltzmannHSLxdEntropy
import FengWangKac.SharpLowerProjection

/-! # Nonpositive cross terms for centered finite populations -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Late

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

open JointEntropyPair Sharp Sums InformationTheory LongTime KacFisherPropagation
open ParticleFI ParticleFI.Marginal Continuation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {m : ℕ} {j₁ : Fin n} {i₁ i₂ : Fin m}
variable {ξ₀ : Velocity} {h₁ h₂ g₁ g₂ : Velocity → ℝ}
variable {M₀ M₁ M₂ K₁ K₂ δ₀ c₀ a₀ B : ℝ}
variable {L₁ L₂ : Configuration n → ℝ}
variable {V₁ V₂ : Configuration m}
variable {V₃ : Fin n → Configuration n → ℝ}
variable {μ : Measure (Configuration n)}
variable {q₁ q₂ : Pair → ℝ}

/-- A centered array with exchangeable pair moments. -/
structure Balanced (μ : Measure (Configuration n)) (P : Fin n → Configuration n → ℝ)
    (K : ℝ) : Prop where
  sum : ∀ V, ∑ i, P i V = 0
  integrable : ∀ i j, Integrable (fun V => P i V * P j V) μ
  diagonal : ∀ i, (∫ V, P i V * P i V ∂μ) ≤ K
  offDiagonal : ∀ i j k, i ≠ j → i ≠ k →
    (∫ V, P i V * P j V ∂μ) = ∫ V, P i V * P k V ∂μ

theorem Balanced.nonpos (h : Balanced μ V₃ K) (hij : i ≠ j) :
    (∫ V, V₃ i V * V₃ j V ∂μ) ≤ 0 := by
  let Y l := ∫ V, V₃ i V * V₃ l V ∂μ
  have he : ∑ l, Y l = 0 := by
    unfold Y
    rw [← integral_finset_sum _ (fun l _ => h.integrable i l)]
    simp only [← Finset.mul_sum,h.sum,mul_zero,integral_zero]
  by_contra! hh
  have hn (l : Fin n) : 0 ≤ Y l := by
    by_cases hl : i = l
    · subst l; exact integral_nonneg fun _ => mul_self_nonneg _
    exact hh.le.trans_eq (h.offDiagonal i j l hij hl)
  exact (ne_of_gt (Finset.sum_pos' (s := Finset.univ) (f := Y)
    (fun l _ => hn l) ⟨j,Finset.mem_univ j,hh⟩)) he

theorem Balanced.sample_variance (h : Balanced μ V₃ K) (ι : Fin k ↪ Fin n) :
    Expected μ (fun V => (∑ i, V₃ (ι i) V)^2) (k*K) := by
  let D i j V := V₃ (ι i) V * V₃ (ι j) V
  have hd (i j) : Integrable (D i j) μ := h.integrable _ _
  have he (i) : Expected μ (fun V => ∑ j, D i j V) K := by
    refine ⟨integrable_finset_sum _ (fun j _ => hd i j),?_⟩
    rw [integral_finset_sum _ (fun j _ => hd i j),← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine (add_le_of_nonpos_right ?_).trans (h.diagonal (ι i))
    exact Finset.sum_nonpos fun j hj =>
      h.nonpos (ι.injective.ne (Finset.mem_erase.mp hj).1.symm)
  have hh := Expected.sum (u := fun i V => ∑ j, D i j V) (b := fun _ => K)
    Finset.univ (fun i _ => he i)
  simp only [D,← Finset.mul_sum,← Finset.sum_mul,← pow_two,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

theorem Balanced.sample_error [IsProbabilityMeasure μ] (h : Balanced μ V₃ K)
    (ι : Fin k ↪ Fin n) (hk : 0 < (k:ℝ)) (hε : 0 < ε) :
    Expected μ (fun V => |(∑ i, V₃ (ι i) V)/k|) (ε + K / (ε*k)) := by
  let U V := ∑ i, V₃ (ι i) V
  have hv := h.sample_variance ι
  have hb := (Expected.const μ ε).add
    (hv.scale (show 0 ≤ (ε*(k:ℝ)^2)⁻¹ by positivity))
  have hn : AEStronglyMeasurable (fun V => |U V|) μ := by
    have hu : (fun V => |U V|) = fun V => √((∑ i, V₃ (ι i) V)^2) := by
      funext V; exact (sqrt_sq_eq_abs _).symm
    rw [hu]
    exact hv.integrable.aemeasurable.sqrt.aestronglyMeasurable
  have hi : AEStronglyMeasurable (fun V => |U V/k|) μ := by
    simp_rw [abs_div]
    exact (hn.aemeasurable.div_const _).aestronglyMeasurable
  have he (V) : |U V/k| ≤ ε + (ε*(k:ℝ)^2)⁻¹ * (U V)^2 := by
    rw [abs_div,abs_of_pos hk,← sub_le_iff_le_add',le_inv_mul_iff₀ (by positivity)]
    field_simp
    nlinarith only [sq_nonneg (|U V|-ε*k),sq_abs (U V),sq_nonneg (ε*k),mul_nonneg
      (abs_nonneg (U V)) (mul_pos hε hk).le]
  have hi' : Integrable (fun V => |U V/k|) μ := hb.integrable.mono' hi
    (ae_of_all _ fun V => (Real.norm_of_nonneg (abs_nonneg _)).le.trans (he V))
  exact ⟨hi',(integral_mono hi' hb.integrable he).trans (hb.le.trans_eq (by field_simp))⟩

end Late
end FengWangKac.Boltzmann
