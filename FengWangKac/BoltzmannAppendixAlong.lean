import FengWangKac.BoltzmannAppendixSpinParts

/-! # Directional calculus on velocity and spoke coordinates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

/-- Differentiability with a specified value in one direction. -/
structure Along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y d : RayPoint) (g : RayPoint → E) (a : E) : Prop where
  diff : DifferentiableAt ℝ g y
  value : fderiv ℝ g y d = a

namespace Along
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d : RayPoint}
    {P Q : RayPoint → E} {p q : E} {k : E → G}

theorem of_diff (h : DifferentiableAt ℝ P y) (d : RayPoint) : Along y d P (fderiv ℝ P y d) :=
  ⟨h,rfl⟩

theorem const (y d : RayPoint) (p : E) : Along y d (fun _ => p) 0 :=
  ⟨differentiableAt_const p,by simp⟩

theorem comp (h : Along y d P p) (hk : DifferentiableAt ℝ k (P y)) :
    Along y d (fun x => k (P x)) (fderiv ℝ k (P y) p) := by
  refine ⟨hk.comp y h.diff,?_⟩
  change fderiv ℝ (k ∘ P) y d = _
  rw [fderiv_comp y hk h.diff,ContinuousLinearMap.comp_apply,h.value]

theorem add (h : Along y d P p) (h' : Along y d Q q) :
    Along y d (fun x => P x + Q x) (p+q) := by
  refine ⟨h.diff.add h'.diff,?_⟩
  rw [fderiv_fun_add h.diff h'.diff,ContinuousLinearMap.add_apply,h.value,h'.value]

theorem sub (h : Along y d P p) (h' : Along y d Q q) :
    Along y d (fun x => P x - Q x) (p-q) := by
  refine ⟨h.diff.sub h'.diff,?_⟩
  rw [fderiv_fun_sub h.diff h'.diff,ContinuousLinearMap.sub_apply,h.value,h'.value]

theorem smul (h : Along y d Φ a) (h' : Along y d P p) :
    Along y d (fun x => Φ x • P x) (a • P y + Φ y • p) := by
  refine ⟨h.diff.smul h'.diff,?_⟩
  rw [fderiv_fun_smul h.diff h'.diff,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,h.value,h'.value,add_comm]

theorem mul (h : Along y d Φ a) (h' : Along y d Ψ B) :
    Along y d (fun x => Φ x * Ψ x) (a * Ψ y + Φ y * B) := h.smul h'

theorem scale (a : ℝ) (h : Along y d P p) :
    Along y d (fun x => a • P x) (a • p) := by
  simpa only [zero_smul,zero_add] using (const y d a).smul h

theorem div (h : Along y d Φ a) (h' : Along y d Ψ B) (hn : Ψ y ≠ 0) :
    Along y d (fun x => Φ x / Ψ x) ((a * Ψ y - Φ y * B)/Ψ y^2) := by
  have hd := (hasDerivAt_inv hn).comp_hasFDerivAt y h'.diff.hasFDerivAt
  have hi : Along y d (fun x => (Ψ x)⁻¹) (-(Ψ y ^ 2)⁻¹ * B) := by
    refine ⟨hd.differentiableAt,?_⟩
    exact (congrArg (fun L : RayPoint →L[ℝ] ℝ => L d) hd.fderiv).trans
      (by simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,h'.value])
  simp_rw [div_eq_mul_inv]
  have he := h.mul hi
  convert he using 1
  field_simp
  ring

theorem clm {L : RayPoint → E →L[ℝ] G} {M : E →L[ℝ] G}
    (h : Along y d L M) (h' : Along y d P p) :
    Along y d (fun x => L x (P x)) (M (P y) + L y p) := by
  refine ⟨h.diff.clm_apply h'.diff,?_⟩
  rw [fderiv_clm_apply h.diff h'.diff,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,h.value,h'.value,add_comm]

theorem norm_sq {P : RayPoint → Velocity} (h : Along y d P ξ) :
    Along y d (fun x => ‖P x‖^2) (2*⟪ξ,P y⟫_ℝ) := by
  refine ⟨h.diff.norm_sq ℝ,?_⟩
  exact (D_norm_sq h.diff d).trans (by rw [D,h.value])

theorem inner_left {P : RayPoint → Velocity} (h : Along y d P ξ) (η : Velocity) :
    Along y d (fun x => ⟪η,P x⟫_ℝ) ⟪η,ξ⟫_ℝ := by
  have hh := h.comp (k := innerSL ℝ η) (innerSL ℝ η).differentiableAt
  rw [(innerSL ℝ η).hasFDerivAt.fderiv] at hh
  exact hh

theorem replace {p' : E} (h : Along y d P p) (he : p = p') : Along y d P p' :=
  he ▸ h

end Along

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
