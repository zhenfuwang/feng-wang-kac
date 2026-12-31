import FengWangKac.BoltzmannHSUjInverse

/-! # Recurring bounded slices from a finite budget of center dissipation -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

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
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

def Drift (b : Angular) (γ α M B : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ v, (∀ w, f w ≤ f v) → M ≤ f v →
    softQ b γ f v ≤ (B*Fisher.Center.diss b γ f - 1)*(f v)^(1+α)

def width (α M B : ℝ) (f : Velocity → ℝ) :=
  1 + 2*(M^(-α)/α+2*B*Fisher.information f)

theorem width_pos (ha : 0 < α) (hM : 0 < M) (hB : 0 < B) (f : Velocity → ℝ) :
    0 < width α M B f := by
  have hi : 0 ≤ Fisher.information f :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  unfold width
  positivity

theorem selection (hu : LogSolution b γ u T c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ha : 0 < α) (hM : 0 < M) (hB : 0 < B)
    (h : ∀ t ∈ Icc 0 T, Drift b γ α M B (u t))
    (hτ : 0 ≤ τ) (hT : τ + width α M B (u 0) ≤ T) :
    ∃ s ∈ Ioc τ T, ∀ w, u s w ≤ M := by
  let F := fun r => Fisher.Center.diss b γ (u r)
  let J := fun t => α * (t/2 - B*(∫ r in (0:ℝ)..t, F r))
  have hc : ContinuousOn F (Icc 0 T) := Fisher.Center.diss_continuous hu hb.folded hγ
  have hj (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt J (α*(1/2-B*F t)) (Icc 0 T) t :=
    (((hasDerivWithinAt_id t (Icc 0 T)).div_const 2).sub
      ((Fisher.Center.primitive hc ht).const_mul B)).const_mul α
  have hn (t) (ht : t ∈ Icc 0 T) : J t ≤ α*(t/2) := by
    refine mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hB.le
      (intervalIntegral.integral_nonneg ht.1 ?_))) ha.le
    intro r hr
    exact Fisher.Center.diss_nonneg b γ (hu.slice _ ⟨hr.1,hr.2.trans ht.2⟩).density
  have he : M^(-α) + α*(τ/2) < J T := by
    have hi : (∫ r in (0:ℝ)..T, F r) ≤ 2*Fisher.information (u 0) :=
      Fisher.Center.bound hu hb hγ hg hd (right_mem_Icc.mpr hu.time)
    unfold width at hT
    unfold J
    have hi' := mul_le_mul_of_nonneg_left hT ha.le
    have hh := div_mul_cancel₀ (M^(-α)) ha.ne'
    linarith only [ha,hi',hh,mul_le_mul_of_nonneg_left hi (mul_pos ha hB).le]
  refine bounded_slice hu hb.folded hγ ha hM (by positivity) (X := α*(T/2))
    (fun t ht => (hn t ht).trans (by gcongr; exact ht.2)) (fun t ht h' =>
      (hn t ht).trans (by gcongr)) he (by simp [J]) ?_ (fun t ht => ⟨_,hj t ht,h t ht⟩)
  exact (lt_add_of_pos_right _ (width_pos ha hM hB _)).trans_le hT

end Late
end Continuation
end FengWangKac.Boltzmann
