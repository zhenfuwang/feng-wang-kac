import FengWangKac.BoltzmannHSLmAE

/-! # Jointly measurable representatives with exact initial trace -/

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



structure Density (f : Velocity → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ v, 0 ≤ f v
  integrable : Integrable f
  mass : (∫ v, f v) = 1

theorem mass_limit (hs : ∀ n, PositiveDensity (seq n)) (hf : Integrable f)
    (ht : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0)) :
    (∫ v, f v) = 1 := by
  suffices |(∫ v, f v) - 1| ≤ 0 by
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  refine ge_of_tendsto' ht (fun n => ?_)
  rw [abs_sub_comm,← (hs n).mass,← integral_sub (hs n).integrable hf]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume) (fun v => seq n v - f v))

namespace Scheme

variable (S : Scheme b γ f)

structure Limit (φ : ℕ → ℕ) (u : ℝ → Velocity → ℝ) : Prop where
  strict : StrictMono φ
  initial : u 0 = f
  joint : Measurable (Function.uncurry u)
  density : ∀ t ≥ 0, Density (u t)
  pointwise : ∀ t ≥ 0,
    ∀ᵐ x ∂volume, Tendsto (fun n => S.path (φ n) t x) atTop (𝓝 (u t x))
  strong : ∀ t ≥ 0, Tendsto (fun n => velocityL1 (S.path (φ n) t) (u t)) atTop (𝓝 0)

def representative (φ : ℕ → ℕ) (t : ℝ) (x : Velocity) : ℝ :=
  max 0 (liminf (fun n : ℕ => freeze (S.path (φ n)) n t x) atTop)

theorem measurable_rep (φ : ℕ → ℕ) :
    Measurable (Function.uncurry (S.representative φ)) := by
  have hm (n : ℕ) : Measurable (Function.uncurry (freeze (S.path (φ n)) n)) := by
    obtain ⟨_,_,_,_,_,h⟩ := S.regular (φ n) n (Nat.cast_nonneg n)
    exact h.curve.measurable
  exact measurable_const.max (Measurable.liminf hm)

theorem initial_rep (φ : ℕ → ℕ) : S.representative φ 0 = f := by
  funext x
  have hh (n : ℕ) : freeze (S.path (φ n)) n 0 x = f x := by
    rw [freeze_eq _ (left_mem_Icc.mpr (Nat.cast_nonneg n)),S.initial]
  have hp := (S.positive 0 (le_refl 0)).pos x
  rw [S.initial] at hp
  rw [representative]
  simp_rw [hh]
  rw [liminf_const,max_eq_right hp.le]

theorem pointwise_rep (φ : ℕ → ℕ) (ht : 0 ≤ t) {U : Space}
    (he : ∀ᶠ n : ℕ in atTop, dist (embed (S.path (φ n) t)) U < (1/2:ℝ)^n) :
    ∀ᵐ x ∂volume, Tendsto (fun n => S.path (φ n) t x) atTop (𝓝 (S.representative φ t x)) ∧
      S.representative φ t x = U x := by
  have hm (n : ℕ) : Measurable (S.path (φ n) t) := by
    obtain ⟨_,_,_,_,_,h⟩ := S.slice (φ n) ht
    exact h.continuous.measurable
  filter_upwards [summable_ae hm (fun _ => (S.positive _ ht).integrable) he] with x hx
  have hl : Tendsto (fun n : ℕ => freeze (S.path (φ n)) n t x) atTop (𝓝 (U x)) := by
    refine hx.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    rw [freeze_eq _ ⟨ht,hn⟩]
  have hn := ge_of_tendsto' hx (fun n => ((S.positive (φ n) ht).pos x).le)
  simp only [representative,hl.liminf_eq,max_eq_right hn,hx,and_self]


theorem ae_rep (φ : ℕ → ℕ) {Y : ℝ → Space}
    (he : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) n, dist (embed (S.path (φ n) t)) (Y t) < (1/2:ℝ)^n)
    (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, Tendsto (fun n => S.path (φ n) t x) atTop (𝓝 (S.representative φ t x)) ∧
      S.representative φ t x = Y t x := by
  apply S.pointwise_rep φ ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
  exact he n t ⟨ht,hn⟩

private theorem to_L1 {Y : Space} (hf : f =ᵐ[volume] ⇑Y)
    (hi : ∀ n, Integrable (seq n))
    (hY : Tendsto (fun n => embed (seq n)) atTop (𝓝 Y)) :
    Integrable f ∧ Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0) := by
  have hk := (L1.integrable_coeFn Y).congr hf.symm
  have hu : embed f = Y := Lp.ext ((ae_embed hk).trans hf)
  exact ⟨hk,(embed_tendsto hi hk).mp (hu.symm ▸ hY)⟩

theorem nonneg_rep (φ : ℕ → ℕ) (t : ℝ) (v : Velocity) : 0 ≤ S.representative φ t v := by
  unfold representative
  exact le_max_left _ _

theorem measurable_rep_slice (φ : ℕ → ℕ) (t : ℝ) : Measurable (S.representative φ t) := by
  have hm' : Measurable (fun v : Velocity => (t,v)) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def,Function.uncurry] using (S.measurable_rep φ).comp hm'

theorem limit_of_fast (φ : ℕ → ℕ) (hφ : StrictMono φ) {Y : ℝ → Space}
    (hY : ∀ t ≥ 0, Tendsto (fun n => embed (S.path (φ n) t)) atTop (𝓝 (Y t)))
    (he : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) n, dist (embed (S.path (φ n) t)) (Y t) < (1/2:ℝ)^n) :
    S.Limit φ (S.representative φ) := by
  have h (t : ℝ) (ht : 0 ≤ t) : Integrable (S.representative φ t) ∧
      Tendsto (fun n => velocityL1 (S.path (φ n) t) (S.representative φ t)) atTop (𝓝 0) :=
    to_L1 (seq := fun n => S.path (φ n) t) (Y := Y t)
      ((S.ae_rep φ he ht).mono fun _ hx => hx.2)
      (fun n => (S.positive (φ n) ht).integrable) (hY t ht)
  refine ⟨hφ,S.initial_rep φ,S.measurable_rep φ,?_,
    fun t ht => (S.ae_rep φ he ht).mono (fun _ hx => hx.1),fun t ht => (h t ht).2⟩
  intro t ht
  refine ⟨S.measurable_rep_slice φ t,S.nonneg_rep φ t,(h t ht).1,?_⟩
  exact mass_limit (seq := fun n => S.path (φ n) t) (fun n => S.positive (φ n) ht)
    (h t ht).1 (h t ht).2

theorem limit_exists : ∃ φ u, S.Limit φ u := by
  obtain ⟨φ,Y,hφ,hY,he⟩ := S.fast
  exact ⟨φ,S.representative φ,S.limit_of_fast φ hφ hY he⟩

end Scheme
end Continuation.Viscosity
end FengWangKac.Boltzmann
