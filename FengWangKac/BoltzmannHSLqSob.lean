import FengWangKac.BoltzmannHSLqDerivative

/-! # Identify both weak gradients of a strong L1 limit -/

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
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Bernstein

/-- The vector field is twice the weak gradient of the square root.
Both identities are distributional identities for all compactly supported smooth tests. -/
structure SobolevSlice (f : Velocity → ℝ) (G : Velocity → Velocity) : Prop where
  measurable : Measurable G
  mem : MemLp G 2 volume
  root : ∀ p, WeakDerivative (amplitude f) (fun v => (1/2:ℝ) * ⟪G v,p⟫_ℝ) p
  density : ∀ p, WeakDerivative f (fun v => √(f v) * ⟪G v,p⟫_ℝ) p

theorem sobolev_of_weak (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (hs : ∀ n, ∃ c C a A L, LogSlice (seq n) c C a A L)
    (hf : Density f) (ht : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0))
    (hg : Measurable G) (hw : Weak volume 𝒰 (fun n => halfGradient (seq n)) G) :
    SobolevSlice f G := by
  have hd (n) : Density (seq n) := by
    obtain ⟨_,_,_,_,_,h⟩ := hs n
    exact density_of_slice h
  refine ⟨hg,hw.limit,fun p => ?_,fun p => ?_⟩
  · refine ⟨((hw.limit.inner_const (𝕜 := ℝ) p).const_mul (1/2:ℝ)).locallyIntegrable
      (by norm_num),fun ψ hψ hc => ?_⟩
    let W : Velocity → Velocity := ψ • (fun _ : Velocity => p)
    have hcW : Continuous W := hψ.continuous.smul continuous_const
    have hh : HasCompactSupport W := HasCompactSupport.smul_right (f' := fun _ : Velocity => p) hc
    have hm : MemLp W 2 volume := hcW.memLp_of_hasCompactSupport hh
    have he (v : Velocity) (w : Velocity) :
        ψ v * ((1/2:ℝ)*⟪w,p⟫_ℝ) = (1/2:ℝ)*⟪w,W v⟫_ℝ := by
      rw [show W v = ψ v • p by rfl,real_inner_smul_right,mul_left_comm]
    have hl := (inner_root_tendsto hd hf ht (smooth_D hψ p).continuous
      (hc.fderiv_apply ℝ p)).mono_left hu
    simp_rw [he,integral_const_mul]
    refine tendsto_nhds_unique hl (((hw.test hm).const_mul (1/2:ℝ)).neg.congr ?_)
    intro n
    obtain ⟨_,_,_,_,_,h⟩ := hs n
    rw [smooth_parts (amplitude_c1 h) hψ hc p]
    simp_rw [half_derivative h,he,integral_const_mul]
  · refine ⟨(hf.rootL2.integrable_mul (hw.limit.inner_const (𝕜 := ℝ) p)).locallyIntegrable,
      fun ψ hψ hc => ?_⟩
    let W : Velocity → Velocity := ψ • (fun _ : Velocity => p)
    have hcW : Continuous W := hψ.continuous.smul continuous_const
    have hh : HasCompactSupport W :=
      HasCompactSupport.smul_right (f' := fun _ : Velocity => p) hc
    obtain ⟨K,hK⟩ := hh.exists_bound_of_continuous hcW
    have he (g : Velocity → ℝ) (v w : Velocity) :
        ψ v * (√(g v)*⟪w,p⟫_ℝ) = ⟪w,(amplitude g • W) v⟫_ℝ := by
      change _ = ⟪w,√(g v) • (ψ v • p)⟫_ℝ
      rw [real_inner_smul_right,real_inner_smul_right,mul_left_comm]
    have hl := (inner_test_tendsto hd hf ht (smooth_D hψ p).continuous
      (hc.fderiv_apply ℝ p)).mono_left hu
    have hr := hw.moving hu (fun n => (hd n).weight hcW.measurable hK)
      (hf.weight hcW.measurable hK) (weight_strong hd hf ht hcW.measurable hK)
    simp_rw [he]
    refine tendsto_nhds_unique hl (hr.neg.congr ?_)
    intro n
    obtain ⟨_,_,_,_,_,h⟩ := hs n
    rw [smooth_parts (LongTime.slice_c1 h) hψ hc p]
    simp_rw [gradient_derivative h,he]

end Continuation.Viscosity
end FengWangKac.Boltzmann
