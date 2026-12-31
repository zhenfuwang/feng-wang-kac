import FengWangKac.BoltzmannSuperlevelIteration
import FengWangKac.BoltzmannSuperlevelPeak

/-! # Closure of uniform collision-potential bounds along a viscosity limit -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

def Bound (g : Velocity → ℝ) (γ K : ℝ) : Prop :=
  ∀ v, Expected volume (fun w => ‖w-v‖^γ * g w) K

theorem bound_of_nearby (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s < t)
    (hh : ∀ y ∈ Ico s t, ∃ z ∈ Ioc y t, Bound (u z) γ K) :
    Bound (u t) γ K := by
  let r := fun n : ℕ => max s (t-1/(n+1:ℝ))
  have hr (n : ℕ) : r n ∈ Ico s t :=
    ⟨le_max_left _ _,max_lt ht (sub_lt_self _ (by positivity))⟩
  choose τ hτ hw using (fun n => hh (r n) (hr n))
  have ha (n : ℕ) : 0 ≤ τ n := hs.trans ((hr n).1.trans (hτ n).1.le)
  have ht' := hs.trans ht.le
  have hτ' : Tendsto τ atTop (𝓝 t) := by
    have hm := tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n : ℕ => t-1/(n+1:ℝ)) atTop (𝓝 t) by
        simpa only [sub_zero] using hm.const_sub t) tendsto_const_nhds
      (fun n => (le_max_right _ _).trans (hτ n).1.le) fun n => (hτ n).2
  have hu : Tendsto (fun n => velocityL1 (u (τ n)) (u t)) atTop (𝓝 0) := by
    exact squeeze_zero (fun n => velocityL1_nonneg _ _) (fun n => hl.lipschitz (ha n) ht')
      (by simpa using ((hτ'.sub_const t).abs.const_mul S.modulus))
  obtain ⟨φ',_,hv⟩ := extract_ae (fun n => (hl.density _ (ha n)).integrable)
    (hl.density _ ht').integrable hu
  intro v
  exact expected_limit (fun n => hw (φ' n) v)
    (fun n w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      ((hl.density _ (ha (φ' n))).nonneg w))
    (hv.mono fun w h => h.const_mul _)

theorem bound_of_above (hh : ∀ L > K, Bound g γ L) : Bound g γ K := by
  intro v
  refine ⟨(hh (K+1) (lt_add_one _) v).integrable,?_⟩
  by_contra! h
  obtain ⟨L,hL,hL'⟩ := exists_between h
  exact hL'.not_ge (hh L hL v).le

theorem volume_pos (hf : Density f) (hM : 0 < M) (ht : 0 < tail M f) :
    0 < Superlevel.size M f := by
  by_contra! h
  have hz : ∫ v, gate M f v = 0 := le_antisymm h (size_nn _ _)
  have hh := (integral_eq_zero_iff_of_nonneg
    (fun v => (gate_mem M f v).1) (gate_int hf hM)).mp hz
  apply ht.ne'
  apply (tail_zero hf hM).mpr
  filter_upwards [hh] with v hv
  by_contra! he
  simp [Superlevel.gate,he] at hv

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
