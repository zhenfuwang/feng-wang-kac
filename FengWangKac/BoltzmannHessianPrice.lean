import FengWangKac.BoltzmannHessianLinear

/-! # An integrable first variation bound independent of the supporting frame -/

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

theorem linear_bound (hp : 1 < p') (hp' : p' ≤ 2) (hf : Datum f C a L)
    (hm : Maximizer p' (curvature f v) E h₀)
    (hg : |g v| + ‖fderiv ℝ g v‖ + ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M) :
    |linear p' E h₀ (fderiv ℝ (logDensity f) v) v g| ≤
      (27*(L+1)^3) * (bracket v^6 * M) := by
  have hv := bracket_ge_one v
  have hL := hf.nonneg
  have h₁ : L * bracket v^2 ≤ (L+1)*bracket v^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₂ : L * bracket v ≤ (L+1)*bracket v^2 :=
    (mul_le_mul_of_nonneg_left (show bracket v ≤ bracket v^2 by nlinarith) hL).trans h₁
  have hK := one_le_mul_of_one_le_of_one_le (show 1 ≤ L+1 by linarith) (one_le_pow₀ hv (n := 2))
  have hg₀ := abs_nonneg (g v)
  have hg₁ := norm_nonneg (fderiv ℝ g v)
  have hg₂ := norm_nonneg (fderiv ℝ (fderiv ℝ g) v)
  have hi (P : Covector) (i : Fin 3) : |P (E i)| ≤ ‖P‖ := by
    simpa only [Real.norm_eq_abs,hm.ortho.norm_eq_one i,mul_one] using P.le_opNorm (E i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ _i : Fin 3, 9*((L+1)*bracket v^2)^3*M) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    have hq := hm.le_norm i
    have hq' := hq.trans (norm_neg (fderiv ℝ (fderiv ℝ (logDensity f)) v)).le
    exact simple_price hp hp' hK ⟨hm.nonneg i,hq'.trans ((hf.second v).trans h₁)⟩
      ((hi _ i).trans ((hf.first v).trans h₂)) (by linarith) ((hi _ i).trans (by linarith))
      (by linarith) ((diag_le hm.ortho _ i).trans (by linarith))
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

theorem envelope (hp : 1 < p') (hp' : p' ≤ 2) (hu : Orbit b γ u T s) :
    ∃ H : Velocity → ℝ, Integrable H ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ v E h₀, Maximizer p' (curvature (u t) v) E h₀ →
      ∀ r ∈ Icc (0:ℝ) T,
        |linear p' E h₀ (fderiv ℝ (logDensity (u t)) v) v (Q (full b γ) (u r) (u r))| ≤ H v := by
  obtain ⟨C,L,hf⟩ := hu.rough
  obtain ⟨M,hM,_,hm⟩ := velocity_bound hu
  exact ⟨_,hM.const_mul (27*(L+1)^3),fun t ht v _ _ h r hr =>
    linear_bound hp hp' (hf t ht) h (hm r hr v)⟩

end Fisher.Hessian
end FengWangKac.Boltzmann
