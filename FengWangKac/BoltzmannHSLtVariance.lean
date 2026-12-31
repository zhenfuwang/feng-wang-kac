import FengWangKac.BoltzmannHSLtFamily

/-! # Concentration of empirical observables from pair convergence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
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


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Comparison

theorem marginal_mean_label (hn : 2 ≤ n) (he : ExchangeableDensity X₁)
    (hf : PositiveDensity f) (hF : EntropyPair X₁ (tensorDensity f))
    (hJ : Test J₁ M) (hij : i₁ ≠ i₂) :
    2 * mean X₁ J₁ = ∫ V, J₁ (extract i₁ i₂ V) * X₁ V := by
  rw [marginal_mean hn he hf hF hJ,← mean_label hn he hf hF hJ hij,
    ← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  simp_rw [mul_comm (X₁ _)]

theorem one_label (hz : ∀ n, 2 ≤ n → ParticleLaw f C a (Z n s))
    (hC : 0 < C) (ha : 0 < a) (hu : PositiveDensity (u s)) (h : WeakPairConvergence Z u s)
    (hc : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1) :
    Tendsto (marginalObservable (family Z s) (tensorTest (fun _ : Fin 1 => ψ))) atTop
      (𝓝 (∫ v, ψ v * u s v)) := by
  let J := fun p : Pair => ψ p.1
  have hJ : Test J 1 := ⟨hc.measurable.comp measurable_fst,zero_le_one,fun _ => hb _⟩
  have hh := (h J _ hJ (hc.comp continuous_fst)).const_mul 2
  have he : (∫ p, product (u s) (u s) p * J p) = ∫ v, ψ v * u s v := by
    simp only [J,product,mul_right_comm (u s _) (u s _) (ψ _),mul_comm (u s _) (ψ _)]
    rw [Measure.volume_eq_prod,integral_prod_mul (fun v => ψ v * u s v) (u s),hu.mass,mul_one]
  rw [he,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hF := (profile_bound hC ha (hz n hn) hn).1
  rw [marginal_mean_label hn (hz n hn).symmetric (thermal_density
    (by positivity : 0 < 1/(2*a)) 0) hF hJ (by simp [i,j] : i ≠ j),
    marginalObservable,dif_pos (show 1 ≤ n by omega)]
  exact Empirical.coordinate_one (hz n hn).symmetric (hz n hn).integrable
    (by omega) hc hb i

theorem two_labels (hz : ∀ n, 2 ≤ n → ParticleLaw f C a (Z n s))
    (hC : 0 < C) (ha : 0 < a) (h : WeakPairConvergence Z u s)
    (hc : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1) :
    Tendsto (marginalObservable (family Z s) (tensorTest (fun _ : Fin 2 => ψ))) atTop
      (𝓝 ((∫ v, ψ v * u s v)^2)) := by
  let J := fun p : Pair => ψ p.1 * ψ p.2
  have hJ : Test J 1 := ⟨(hc.measurable.comp measurable_fst).mul
    (hc.measurable.comp measurable_snd),zero_le_one,fun p => by
      simp only [J,abs_mul]
      exact mul_le_one₀ (hb _) (abs_nonneg _) (hb _)⟩
  have hh := (h J _ hJ ((hc.comp continuous_fst).mul (hc.comp continuous_snd))).const_mul 2
  have he : (∫ p, product (u s) (u s) p * J p) = (∫ v, ψ v * u s v)^2 := by
    let F := fun v => ψ v * u s v
    have he (p : Pair) : product (u s) (u s) p * J p = F p.1 * F p.2 := by
      unfold product J F
      ring
    simp_rw [he]
    rw [Measure.volume_eq_prod,integral_prod_mul F F,sq]
  rw [he,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [marginal_read hz hC ha hJ] with n hn
  have hJ' : read J = tensorTest (fun _ : Fin 2 => ψ) := by
    ext V
    simp [read,J,tensorTest,Fin.prod_univ_two,extract]
  rw [hn,hJ',← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]

end Comparison

/-- Mean-square convergence of all bounded continuous empirical observables. -/
def EmpiricalL2 (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  ∀ ψ : Velocity → ℝ, Continuous ψ → (∀ v, |ψ v| ≤ 1) →
    Tendsto (fun n => ∫ V, (empiricalAverage ψ V - ∫ v, ψ v * u s v)^2 * family Z s n V)
      atTop (𝓝 0)

theorem WeakPairConvergence.variance (h : WeakPairConvergence Z u s)
    (hu : PositiveDensity (u s)) (hC : 0 < C) (ha : 0 < a)
    (hz : ∀ n, 2 ≤ n → ParticleLaw f C a (Z n s)) :
    EmpiricalL2 Z u s := by
  intro ψ hc hb
  have h₁ := Comparison.one_label hz hC ha hu h hc hb
  have h₂ := Comparison.two_labels hz hC ha h hc hb
  let m := ∫ v, ψ v * u s v
  have hh := ((tendsto_const_div_atTop_nhds_zero_nat 2).add
    (h₂.sub_const (m^2)).abs).add ((h₁.sub_const m).abs.const_mul 2)
  simp only [m,sub_self,abs_zero,mul_zero,add_zero] at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact integral_nonneg_of_ae ((hz n hn).bounds.mono fun V hv =>
      mul_nonneg (sq_nonneg _) hv.1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hF := hz n hn
  simp only [marginalObservable,dif_pos hn,dif_pos (show 1 ≤ n by omega)]
  exact Empirical.variance_le hF.symmetric (hF.bounds.mono fun _ ht => ht.1)
    hF.mass hn hc hb (Empirical.abs_target_le hu hb)

end Continuation.PairLimit
end FengWangKac.Boltzmann
