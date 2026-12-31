import FengWangKac.BoltzmannHSLpCriterion
import FengWangKac.BoltzmannHSEpScheme

/-! # Weak limits of bounded Hilbert space sequences along a prescribed ultrafilter -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {x : ℕ → E} {z : E}

def Converges (𝒰 : Ultrafilter ℕ) (x : ℕ → E) (z : E) : Prop :=
  ∀ y : E, Tendsto (fun n => ⟪x n,y⟫_ℝ) (𝒰 : Filter ℕ) (𝓝 ⟪z,y⟫_ℝ)

theorem bounded_ultra (𝒰 : Ultrafilter ℕ) {a : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, ‖a n‖ ≤ C) : ∃ b : ℝ, Tendsto a (𝒰 : Filter ℕ) (𝓝 b) := by
  obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds
    (s := Icc (-C) C) (𝒰.map a) (le_principal_iff.mpr (show ∀ᶠ n in (𝒰 : Filter ℕ),
      a n ∈ Icc (-C) C from Eventually.of_forall fun n =>
        abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (h n))))
  exact ⟨b,hb⟩

theorem compact (𝒰 : Ultrafilter ℕ) (h : ∀ n, ‖x n‖ ≤ C) :
    ∃ z : E, Converges 𝒰 x z := by
  choose a ha using fun y : E => bounded_ultra 𝒰 (a := fun n => ⟪x n,y⟫_ℝ)
    (fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h n) (norm_nonneg y)))
  let l : E →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun y z => tendsto_nhds_unique (ha (y+z))
        (((ha y).add (ha z)).congr' (Eventually.of_forall fun n => (inner_add_right _ _ _).symm))
      map_smul' := fun c y => tendsto_nhds_unique (ha (c • y))
        (((ha y).const_mul c).congr' (Eventually.of_forall fun n => (inner_smul_right _ _ _).symm)) }
  have hl (y : E) : ‖l y‖ ≤ C * ‖y‖ :=
    le_of_tendsto' (ha y).norm (fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h n) (norm_nonneg y)))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (l.mkContinuous C hl),fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ha y

omit [CompleteSpace E] in
theorem Converges.bound (h : Converges 𝒰 x z)
    (hc : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x n‖^2 ≤ C) : ‖z‖^2 ≤ C := by
  have hh : Tendsto (fun n => 2*⟪x n,z⟫_ℝ - ‖z‖^2) (𝒰 : Filter ℕ) (𝓝 (‖z‖^2)) := by
    have ht := ((h z).const_mul 2).sub_const (‖z‖^2)
    rwa [real_inner_self_eq_norm_sq,show 2*‖z‖^2-‖z‖^2 = ‖z‖^2 by ring] at ht
  apply le_of_tendsto hh
  filter_upwards [hc] with n hn
  have hx := sq_nonneg ‖x n-z‖
  rw [norm_sub_sq_real] at hx
  linarith only [hx,hn]

theorem Converges.linear {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : Converges 𝒰 x z) (A : E →L[ℝ] F) : Converges 𝒰 (fun n => A (x n)) (A z) := by
  intro y
  let L := (InnerProductSpace.toDualMap ℝ F y).comp A
  have hh := h ((InnerProductSpace.toDual ℝ E).symm L)
  have hL (u : E) : ⟪u,(InnerProductSpace.toDual ℝ E).symm L⟫_ℝ = ⟪A u,y⟫_ℝ := by
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply,real_inner_comm y]
    rfl
  simpa only [hL] using hh

end Hilbert

end Continuation.Viscosity
end FengWangKac.Boltzmann
