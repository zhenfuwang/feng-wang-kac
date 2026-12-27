import FengWangKac.BoltzmannStrongEntropy

/-! # Quantitative entropy comparison before removing the energy cutoff -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}
variable {K : ℝ} {G : Configuration n → ℝ}
open scoped Topology

namespace GaussianCurve

theorem portion_rate (hu : GaussianCurve u T c C a A) (hw : W.pair.Bounded L)
    (hq : SolvesCutoff W u T) (hn : 2 ≤ n) (hp : 0 < s) (hp' : 2*s ≤ 1)
    (ha : s < a/A) (ht : t ∈ Icc 0 T)
    (hK : 0 < retained (lowEnergy K n) (tensorDensity (u 0))) :
    let x := hu.initial.portion K n
    let y := (particleForm hn hw).flow t x
    let p := (n:ℝ) ^ (-kappa s)
    let h₀ := (n:ℝ)⁻¹ * (-log (retained (lowEnergy K n) (tensorDensity (u 0))))
    EntropyPair y (tensorDensity (u t)) ∧ normalizedEntropy y (tensorDensity (u t)) ≤
      (h₀ + p) * exp (productionConstant c C a A s * L * t) - p := by
  intro x y p h₀
  have hs := lowEnergy_sector K n
  have ht₀ := left_mem_Icc.mpr hu.time
  have hx := hu.initial.portion_ae K n
  obtain ⟨d,M,hb⟩ := hs.conditioned_band (hu.density _ ht₀) (hu.bounds _ ht₀) hK hx
  have hm : (∫ V, x V) = 1 := (integral_congr_ae hx).trans (conditioned_mass hK)
  have he := conditioned_symmetric K (u 0) hx
  have hi : normalizedEntropy x (tensorDensity (u 0)) = h₀ :=
    conditioned_entropy hK (tensorDensity_pos (hu.density _ ht₀).pos) hx
  refine ⟨hs.entropy_pair (hu.density t ht) (hu.bounds t ht) (hs.flow_band hn hw hb ht.1)
    ((hs.flow_mass hn hw hb ht.1).trans hm),?_⟩
  have hr := hs.matched_rate hn hw hu hq hb hm he hp hp' ha ht
  simp only [Form.flow_zero] at hr
  rw [le_sub_iff_add_le,← hi]
  exact hr

theorem bounded_rate (hu : GaussianCurve u T c C a A) (hw : W.pair.Bounded L)
    (hq : SolvesCutoff W u T) (hn : 2 ≤ n) (hp : 0 < s) (hp' : 2*s ≤ 1)
    (ha : s < a/A) (ht : t ∈ Icc 0 T) :
    let y := hu.initial.boundedFlow hn hw t
    EntropyPair y (tensorDensity (u t)) ∧ normalizedEntropy y (tensorDensity (u t)) ≤
      (n:ℝ)^(-kappa s) * (exp (productionConstant c C a A s * L * t) - 1) := by
  intro y
  let p := (n:ℝ)^(-kappa s)
  let D := exp (productionConstant c C a A s * L * t)
  let μ := fun m : ℕ => retained (lowEnergy m n) (tensorDensity (u 0))
  let B := fun m => ((n:ℝ)⁻¹ * (-log (μ m)) + p) * D - p
  have hm : Tendsto μ atTop (𝓝 1) := hu.initial.retained_one hn
  have hl : Tendsto B atTop (𝓝 (p * (D-1))) := by
    have h := (((((hm.log one_ne_zero).neg.const_mul (n:ℝ)⁻¹).add_const p).mul_const
      D).sub_const p)
    simpa only [log_one,neg_zero,mul_zero,zero_add,mul_sub,mul_one] using h
  refine entropy_strong_limit (Q := fun _ => tensorDensity (u t)) hn
    (hu.initial.portion_flow_limit hn hw t) (ae_of_all _ fun _ => tendsto_const_nhds)
    (hu.initial.bounded_law hn hw ht.1).mass (tensorDensity_mass_one (hu.density t ht).mass)
    (ae_of_all _ (tensorDensity_pos (hu.density t ht).pos)) ?_ hl
  filter_upwards [hm.eventually (lt_mem_nhds zero_lt_one)] with m hm'
  exact hu.portion_rate hw hq hn hp hp' ha ht hm'

end GaussianCurve
end FengWangKac.Boltzmann
