import FengWangKac.BoltzmannHSLmDiagonal

/-! # Velocity L¹ classes and compactness after Gaussian convolution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Relaxation

abbrev Space := Lp ℝ 1 (volume : Measure Velocity)

def embed (f : Velocity → ℝ) : Space := by
  classical
  exact if hi : Integrable f then hi.toL1 f else 0

theorem ae_embed (hi : Integrable f) : ⇑(embed f) =ᵐ[volume] f := by
  classical
  rw [embed,dif_pos hi]
  exact hi.coeFn_toL1

theorem dist_embed (hf : Integrable f) (hg : Integrable g) :
    dist (embed f) (embed g) = velocityL1 f g := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (embed f) (embed g),ae_embed hf,ae_embed hg]
    with x h hh hk
  rw [h,Pi.sub_apply,hh,hk,Real.norm_eq_abs]

theorem embed_tendsto (hi : ∀ n, Integrable (seq n)) (hf : Integrable f) :
    Tendsto (fun n => embed (seq n)) atTop (𝓝 (embed f)) ↔
      Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun n => dist_embed (hi n) hf]

theorem extract_ae (hi : ∀ n, Integrable (seq n)) (hf : Integrable f)
    (ht : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => seq (φ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((embed_tendsto hi hf).mpr ht)).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h,ae_all_iff.mpr (fun n => ae_embed (hi n)),ae_embed hf]
    with x hx hh he
  rw [← he]
  exact hx.congr' (Eventually.of_forall fun n => hh (φ n))

namespace Scheme

variable (S : Scheme b γ f)

theorem compact_blur (ht : 0 ≤ t) (ha : 0 < a) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x : Space,
      Tendsto (fun n => embed (blur a (S.path (φ (ψ n)) t))) atTop (𝓝 x) := by
  obtain ⟨ψ,hψ,g,_,hg⟩ := Relaxation.compact (seq := fun n => S.path (φ n) t)
    (fun _ => S.positive _ ht) ha
  obtain ⟨M,hM⟩ := S.blurred ha
  have hh : Tight (fun n => blur a (S.path (φ (ψ n)) t)) g (thermalScale a) M :=
    ⟨fun _ => blur_continuous (S.positive _ ht) ha,
      fun _ v => ((blur_density (S.positive _ ht) ha).pos v).le,
      fun _ => blur_bound (S.positive _ ht) ha,fun _ => hM _ _ ht,hg⟩
  have hi : Integrable g := by
    refine hh.expected.integrable.mono' hh.measurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (hh.pos v)]
    exact le_mul_of_one_le_left (hh.pos v) (one_le_pow₀ (bracket_ge_one v))
  exact ⟨ψ,hψ,embed g,(embed_tendsto
    (fun _ => (blur_density (S.positive _ ht) ha).integrable) hi).mpr hh.l1⟩

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
