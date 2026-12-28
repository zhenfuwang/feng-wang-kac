import FengWangKac.SharpBorelLikelihood

/-! # The static local entropy proposition for exchangeable probability laws -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

open InformationTheory
universe u

/-- An exponent strictly above one controls the excess over the one-label
entropy on every standard Borel space. All the divergences are finite. -/
theorem static_kl {δ : ℝ} (hδ : 0 < δ) (hm : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
      (μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ} (P : Measure (Block E n))
      [IsProbabilityMeasure P], Exchangeable P → P ≪ iid μ n →
      (∫⁻ x, (P.rnDeriv (iid μ n) x)^(1+δ) ∂iid μ n) ≤ ENNReal.ofReal M →
      (∀ k, ∀ hk : k ≤ n, klDiv (project hk P) (iid μ k) ≠ ∞) ∧
      ∀ k, 1 ≤ k → ∀ hk : k ≤ n, ∀ h₁ : 1 ≤ n,
        let D := (klDiv (project hk P) (iid μ k)).toReal -
          k * (klDiv (project h₁ P) (iid μ 1)).toReal
        0 ≤ D ∧ D ≤ C * k * ((k:ℝ)-1) / (n:ℝ)^2 := by
  have hp : 1 < 1 + δ := lt_add_of_pos_right _ hδ
  obtain ⟨C,hC,h⟩ := static_entropy.{u} hp hm
  refine ⟨C,hC,?_⟩
  intro E _ _ μ _ n P _ hx ha hb
  have he := likelihood_eq ha
  have hr := likelihood_measurable P (iid μ n)
  have hn : 0 ≤ᵐ[iid μ n] likelihood P (iid μ n) :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  obtain ⟨hi,hb'⟩ := likelihood_power (zero_le_one.trans hp.le) hm hb
  have hd := fun {k : ℕ} (hk : k ≤ n) => block_divergence hr hn he hp hi hk
  refine ⟨fun _ hk => (hd hk).1,?_⟩
  intro k hk hkn h₁
  dsimp only
  rw [(hd hkn).2,(hd h₁).2]
  exact h μ hr (hx.symmetric hr hn he) hn (mass hr hn he).2 hi hb' k hk hkn h₁

end FengWangKac.Sharp.Borel
