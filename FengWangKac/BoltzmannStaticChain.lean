import FengWangKac.BoltzmannStaticPayment

/-! # An entropy comparison with a single fixed-order marginal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal
variable {Y₁ : ∀ k, Configuration k → ℝ} {Λ₁ : DeFinetti Y₁ I}
variable {P₂ : (Configuration n → ℝ) → ℝ} {M₀ E₁ J₀ a₁ b₁ : ℝ}
variable {P₃ : (Configuration (n-j₀) → ℝ) → ℝ}

def Net (h : Velocity → ℝ) (δ : ℝ) (T : Finset (Velocity → ℝ)) :=
  ∀ f I, Site f I 0 → ∃ ξ ∈ T,
    velocityL1 f h ≤ 2*δ*siteCost f I 0 + 2*(read f ξ - read h ξ)

theorem predict_fine (hg : PositiveDensity g) (hh : Density h)
    (hT : Menu T₁) (ht : Net h δ T₁) (hk : 0 < k₁)
    (ι : Fin k₁ ↪ Fin n) (i : Fin n) :
    Predicts g δ i (forecast g h hT ι) := by
  intro F hs hF f I hf he
  obtain ⟨ξ,hξ,hp⟩ := ht f I hf
  have hx := hT.predict hs hF hg (positive_count i) he hh hξ ι hk
  unfold forecast
  linarith only [hx,hp,Appendix.l1_triangle hf.density.integrable hg.integrable hh.integrable]

theorem predict_safe (hg : PositiveDensity g) (hδ : 0 ≤ δ) (i : Fin n) :
    Predicts g δ i (fun _ => 2) := by
  intro F _ _ f I hf _
  have hd := hf.density
  have hi : velocityL1 f g ≤ 2 := by
    refine (integral_mono (hd.integrable.sub hg.integrable).abs
      (hd.integrable.add hg.integrable) fun v => ?_).trans_eq ?_
    · change |f v - g v| ≤ f v + g v
      exact abs_le.mpr ⟨by linarith [hd.nonneg v],by linarith [hg.pos v]⟩
    rw [integral_add' hd.integrable hg.integrable,hd.mass,hg.mass]
    norm_num
  exact hi.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (zero_le_one.trans hf.one_le)))

def base (m : ℕ) (B C M R δ I E : ℝ) := coefficient m B C M R δ * (1+I^2+E)

theorem entropy_block (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : Reference g m C M) (hi : FisherLaw F I) (hm : Balance F g E₁)
    (hE : 0 ≤ E₁) (hB : 0 < B) (hb : Budget B) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hh : Density h) (hT : Menu T₁) (ht : Net h δ T₁)
    (hk : 0 < k₁) (hn : k₁+2 ≤ n) (hkn : k₁ ≤ n) :
    let a := base m B C M R δ I E₁
    let b := price C R
    n * normalizedEntropy F (tensorDensity g) ≤
      n * (a + b * (2 * Marginal.expect (marginalDensity hkn F) (hT.response h) +
        velocityL1 g h)) + ((k₁:ℝ)+2)*(a+b*2) := by
  intro a b
  have ha : 0 ≤ a := mul_nonneg (coefficient_nn m hB hg.level hg.budget hR hδ)
    (by positivity)
  have hp : 0 < b := price_pos hg.level hR
  have hd : 0 ≤ Marginal.expect (marginalDensity hkn F) (hT.response h) :=
    integral_nonneg_of_ae ((hF.marginal hg.law hkn).nonneg.mono fun _ hv =>
      mul_nonneg (hT.nonneg _ _) hv)
  have he := velocityL1_nonneg g h
  rw [show (k₁:ℝ)+2 = 0 + ((k₁+2:ℕ):ℝ) by push_cast; ring]
  refine sum_entropy hs hF hg.law (by positivity) le_rfl (by omega) hn ?_ ?_
  · intro j hj
    exact increment hs hF hg hi hm hB hb hR hδ hj ⟨0,by omega⟩
      (predict_safe hg.law hδ _) (fixed_charge hF hg.law _ _)
  intro j hj
  let ι := Fin.castLEEmb (show k₁ ≤ n-j by omega)
  rw [zero_mul,add_zero]
  exact increment hs hF hg hi hm hB hb hR hδ (by omega : j+1 ≤ n) ⟨0,by omega⟩
    (predict_fine hg.law hh hT ht hk ι _)
    (forecast_charge hs hF hg.law hh hT _ hkn ι)

end Static
end Late
end FengWangKac.Boltzmann
