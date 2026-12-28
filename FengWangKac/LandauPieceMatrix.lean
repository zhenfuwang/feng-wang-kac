import FengWangKac.LandauPieceKernel

/-! # Continuity in the datum of the convolved matrix and its trace bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Bounded.bilinear_int (hf : Bounded f K) (hc : Continuous f) (v p q : Velocity) :
    Integrable (fun w => ⟪p,coulomb (v-w) q⟫_ℝ * f w) := by
  have hm : Measurable (fun w => ⟪p,coulomb (v-w) q⟫_ℝ * f w) := by
    unfold coulomb
    fun_prop
  exact ((envelope_int v).const_mul _).mono' hm.aestronglyMeasurable (hf.kernel v p q)

theorem Bounded.coefficient (hf : Bounded f K) (hc : Continuous f) (v : Velocity) :
    HasLandauCoefficient f v := fun p => hf.bilinear_int hc v p p

theorem Bounded.bilinear (hf : Bounded f K) (hc : Continuous f) (v p q : Velocity) :
    |landauBilinear f v p q| ≤ ‖p‖*‖q‖*K * cost := by
  rw [landauBilinear,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (hf.bilinear_int hc v p q).norm ((envelope_int v).const_mul _) (hf.kernel v p q)).trans_eq ?_)
  rw [integral_const_mul,envelope_mass]

theorem Bounded.frame (hf : Bounded f K) (hc : Continuous f) (hn : ∀ v, 0 ≤ f v) (v : Velocity) :
    ∃ S : DiffusionFrame, (∀ p, frameQuadratic S p = landauQuadratic f v p) ∧
      frameTrace S ≤ 3*K*cost := by
  obtain ⟨S,hs⟩ := exists_landau_frame (ae_of_all _ hn) (hf.coefficient hc v)
  refine ⟨S,hs,?_⟩
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, K*cost := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hs]
      have hh := hf.bilinear hc v (basis i) (basis i)
      rw [norm_basis,one_mul,one_mul] at hh
      exact (le_abs_self _).trans hh
    _ = _ := by simp [mul_assoc]

theorem matrix_difference (hf : Bounded f K) (hg : Bounded g L)
    (hc : Continuous f) (hd : Continuous g) (he : Bounded (f-g) M) (v : Velocity)
    (i j : Fin 3) :
    |landauBilinear f v (basis i) (basis j) - landauBilinear g v (basis i) (basis j)| ≤
      M*cost := by
  have hh := he.bilinear (hc.sub hd) v (basis i) (basis j)
  rw [norm_basis,norm_basis,one_mul,one_mul] at hh
  unfold landauBilinear at hh ⊢
  simp_rw [Pi.sub_apply,mul_sub] at hh
  rwa [integral_sub (hf.bilinear_int hc v _ _) (hg.bilinear_int hd v _ _)] at hh

theorem Piece.envelope (hu : Piece u T K) (ht : t ∈ Icc 0 T) : Bounded (u t) K := hu.bound ht

end Landau

end FengWangKac
