import FengWangKac.BoltzmannHSLqLinear

/-! # Testing weak limits by strongly convergent fields -/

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



theorem strong_vec (hm : ∀ n, MemLp (Vs n) 2 μ) (h : MemLp V 2 μ)
    (ht : Tendsto (fun n => ∫ x, ‖Vs n x - V x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => vec μ (Vs n)) atTop (𝓝 (vec μ V)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (n) : ‖vec μ (Vs n) - vec μ V‖ = √(∫ x, ‖Vs n x - V x‖^2 ∂μ) := by
    rw [← vec_sub (hm n) h,← Real.sqrt_sq (norm_nonneg (vec μ (Vs n - V))),
      vec_square ((hm n).sub h)]
    rfl
  simp_rw [he]
  simpa only [Real.sqrt_zero] using ht.sqrt

theorem Weak.moving (h : Weak μ 𝒰 Vs V) (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (hm : ∀ n, MemLp (Ws n) 2 μ) (hw : MemLp W 2 μ)
    (ht : Tendsto (fun n => vec μ (Ws n)) atTop (𝓝 (vec μ W))) :
    Tendsto (fun n => ∫ x, ⟪Vs n x,Ws n x⟫_ℝ ∂μ) (𝒰 : Filter ℕ)
      (𝓝 (∫ x, ⟪V x,W x⟫_ℝ ∂μ)) := by
  obtain ⟨C,hC⟩ := h.bound
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp (ht.mono_left hu)).const_mul C
  rw [mul_zero] at hh
  have hs : Tendsto (fun n => ⟪vec μ (Vs n),vec μ (Ws n)-vec μ W⟫_ℝ) (𝒰 : Filter ℕ)
      (𝓝 0) :=
    squeeze_zero_norm (fun n => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) hh
  have hz := hs.add (h.tends (vec μ W))
  simp only [inner_sub_right,sub_add_cancel,zero_add,fun n => vec_inner (h.mem n) (hm n),
    vec_inner h.limit hw] at hz
  exact hz

theorem smul_l2 {a : Ω → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ C) (hv : MemLp V 2 μ) :
    MemLp (a • V) 2 μ :=
  (hv.const_smul C).mono
    (ha.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (ae_of_all _ (fun x => by
      change ‖a x • V x‖ ≤ ‖C • V x‖
      simp only [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb _).trans (le_abs_self C)) (norm_nonneg _)))

theorem smul_bound {a : Ω → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ C)
    (hv : MemLp V 2 μ) : ‖vec μ (a • V)‖ ≤ |C| * ‖vec μ V‖ := by
  have he := Lp.norm_le_norm_of_ae_le (f := vec μ (a • V)) (g := vec μ (C • V))
  rw [← Real.norm_eq_abs,← norm_smul,← vec_smul C hv]
  apply he
  filter_upwards [vec_ae (smul_l2 ha hb hv),vec_ae (hv.const_smul C)] with x hx hy
  rw [hx,hy]
  change ‖a x • V x‖ ≤ ‖C • V x‖
  simp only [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hb _).trans (le_abs_self C)) (norm_nonneg _)

end Continuation.Viscosity
end FengWangKac.Boltzmann
