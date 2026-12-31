import FengWangKac.BoltzmannDissipativeChain

/-! # Transferring the decay scale through the square test at both endpoints -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem read_eq (hn : 2 ≤ n) (ht : s ≤ T) (hp : PositiveDensity (u s))
    (P : Scheme b γ f) (B₀ : Fluctuation.Terminal n) (j : ℕ) :
    traceMoment P B₀ j u T s = ∫ V, tensorDensity (u s) V * (read P B₀ T s j V)^2 := by
  have hz := read_subunit P B₀ j hn ht
  rw [traceMoment,dif_pos hn,moment_eq _ _ _ hp.integrable ht]
  refine integral_congr_ae ?_
  filter_upwards [value_ae hz] with V hv
  rw [Restart.read,dif_pos hn] at hv ⊢
  rw [hv]

theorem read_jensen (hg : PositiveDensity g) (hz : Subunit z) :
    (∫ V, tensorDensity g V * z V)^2 ≤ ∫ V, tensorDensity g V * (z V)^2 := by
  let a := ∫ V, tensorDensity g V * z V
  have hi := tensorDensity_integrable (N := n) hg.integrable
  have hu := (hz.paired hi).const_mul (2*a)
  have hv := hi.const_mul (a^2)
  have hw := (square_unit hz).paired hi
  have hh : 2*a*a - a^2 ≤ ∫ V, tensorDensity g V * testSquare z V := by
    refine le_trans (le_of_eq ?_) (integral_mono_ae (hu.sub hv) hw ?_)
    · rw [integral_sub' hu hv,integral_const_mul,integral_const_mul,
        tensorDensity_mass_one hg.mass,mul_one]
    filter_upwards [square_ae hz] with V hV
    rw [Pi.sub_apply,hV]
    linarith only [mul_nonneg (tensorDensity_pos hg.pos V).le (sq_nonneg (a - z V))]
  rw [show (∫ V, tensorDensity g V * z V)^2 = 2*a*a - a^2 from by unfold a; ring]
  exact hh.trans_eq (integral_congr_ae ((square_ae hz).mono fun V hv =>
    congrArg (tensorDensity g V * ·) hv))

theorem final_le (hn : 2 ≤ n) (hp : PositiveDensity (u T)) (P : Scheme b γ f)
    (B₀ : Fluctuation.Terminal n) (j : ℕ) :
    0 ≤ traceMoment P B₀ j u T T ∧
      traceMoment P B₀ j u T T ≤ ∫ V, tensorDensity (u T) V * B₀.test V := by
  have hz := read_subunit P B₀ j hn (le_refl T)
  rw [read_eq hn le_rfl hp]
  rw [Restart.read,dif_pos hn,backward,sub_self,Form.flow_zero] at hz ⊢
  have hi := tensorDensity_integrable (N := n) hp.integrable
  refine ⟨integral_nonneg fun V => mul_nonneg (tensorDensity_pos hp.pos V).le (sq_nonneg _),?_⟩
  refine le_trans (le_of_eq ?_) (integral_mono_ae ((square_unit hz).paired hi) (hz.paired hi) ?_)
  · exact integral_congr_ae ((square_ae hz).mono fun V hv =>
      congrArg (tensorDensity (u T) V * ·) hv.symm)
  filter_upwards [hz,square_ae hz] with V hv hw
  rw [hw,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hv.1 hv.2) (tensorDensity_pos hp.pos _).le

theorem square_fast {a b : ℕ → ℝ} (ha : Fast size a)
    (hb : ∀ᶠ n in atTop, (b n)^2 ≤ a n) : Fast size b := by
  intro k hk
  have h := (ha (2*k) (by omega)).sqrt
  rw [Real.sqrt_zero] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ h)
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,mul_pow,← pow_mul,
    show k * size n * 2 = 2*k*size n by ring]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn (by positivity))

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
