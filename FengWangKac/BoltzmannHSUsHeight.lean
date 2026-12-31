import FengWangKac.BoltzmannHSUrRegularity
import FengWangKac.BoltzmannHSLpPower

/-! # Continuous velocity suprema on logarithmically controlled windows -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Peaks
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity
variable {Y₀ κ : ℝ}
open scoped NNReal

def height (f : Velocity → ℝ) := ⨆ v, f v

theorem dominates (h : LogSlice f c C a A L) (v : Velocity) : f v ≤ height f := by
  have hs : BddAbove (range f) := ⟨C,by
    rintro _ ⟨w,rfl⟩
    exact h.bounds.upper_const w⟩
  exact le_ciSup hs v

theorem height_pos (h : LogSlice f c C a A L) : 0 < height f :=
  (h.density.pos 0).trans_le (dominates h _)

theorem height_eq (h : LogSlice f c C a A L) (hv : ∀ w, f w ≤ f v) : height f = f v :=
  le_antisymm (ciSup_le hv) (dominates h _)

theorem height_bound (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) :
    ∃ M ≥ (0:ℝ), ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      height (u t) - height (u s) ≤ M*|t-s| := by
  have hp := regular_path hu hb hγ
  let L' := secondPrice C a L 8
  have hl : 0 ≤ L' := (hp.second 0 (left_mem_Icc.mpr hu.time)).nonneg
  let M := L'*L'*Decay.price 4 b γ
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hl hl) (Decay.price_nonneg _ _ _)
  have hm (t) (ht : t ∈ Icc 0 T) (v : Velocity) : ‖softQ b γ (u t) v‖ ≤ M := by
    have hh := hp.bound hb hγ t v
    rw [rhs,freeze_eq _ ht,Decay.collision_self _ _ (hu.slice _ ht).density] at hh
    exact hh.trans (mul_le_of_le_one_right hM (Decay.tail_one _ _))
  refine ⟨M,hM,fun s hs t ht => sub_le_iff_le_add.mpr (ciSup_le fun v => ?_)⟩
  have hh := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => time_within hu hb hγ hr v) (fun r hr => hm r hr v) hs ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hh)).trans
    (add_le_add le_rfl (dominates (hu.slice _ hs) v))

theorem height_continuous (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) :
    ContinuousOn (fun t => height (u t)) (Icc 0 T) := by
  obtain ⟨M,hM,hm⟩ := height_bound hu hb hγ
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨M,hM⟩) ?_).continuousOn
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  apply abs_le.mpr
  have hh := hm s hs t ht
  rw [abs_sub_comm] at hh
  exact ⟨by change -(M*|s-t|) ≤ _; linarith only [hh],hm t ht s hs⟩

end FengWangKac.Boltzmann.Continuation.Partial.Peaks
