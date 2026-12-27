import FengWangKac.BoltzmannDecayingGronwall
import FengWangKac.BoltzmannPortionLaplace
import FengWangKac.BoltzmannPortionRate

/-! # Integrating decaying entropy production on energy sectors and passing to the limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem SectorLaw.decaying_balance (hx : SectorLaw S x) (hs : Sector S R) (hn : 2 ≤ n)
    (hw : W.pair.Bounded L) (hu : GaussianCurve u T c C a A) (hq : SolvesCutoff W u T)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hl : 0 < l)
    (hp : ∀ t ∈ Icc 0 T, ∀ k : Fin n,
      let y := (particleForm hn hw).flow t x
      production W y (u t) k ≤ K*B*exp (-l*B*t) *
        (normalizedEntropy y (tensorDensity (u t))+(n:ℝ)⁻¹)) :
    let y := (particleForm hn hw).flow T x
    normalizedEntropy y (tensorDensity (u T)) + (n:ℝ)⁻¹ ≤
      (normalizedEntropy x (tensorDensity (u 0))+(n:ℝ)⁻¹) * exp (K/l) := by
  let k : Fin n := ⟨0,by omega⟩
  let J t := production W ((particleForm hn hw).flow t x) (u t) k
  let H t := normalizedEntropy ((particleForm hn hw).flow t x) (tensorDensity (u t))
  obtain ⟨d,M,hd⟩ := hx.band
  have hh (t) (ht : t ∈ Icc 0 T) :=
    hs.matched_balance hn hw (hu.reference hw hq R) hd hx.symmetric le_rfl k le_rfl ht.1 ht.2
  have h₀ := left_mem_Icc.mpr hu.time
  have hi := (hx.entropy hs (hu.density _ h₀) (hu.bounds _ h₀)).entropy_nonneg
  refine decaying_gronwall (y := fun t => H t+(n:ℝ)⁻¹) (g := J)
    hu.time hK hB hl (add_nonneg hi (by positivity))
    (hh T (right_mem_Icc.mpr hu.time)).1 ?_ (fun t ht => hp t ht k)
  intro t ht
  have he : (∫ r in (0:ℝ)..t, J r) = H t - H 0 := (hh t ht).2
  have hzero : H 0 = normalizedEntropy x (tensorDensity (u 0)) := by simp [H]
  rw [he,hzero]
  linarith

/-- The initial truncation costs exactly the logarithm of the retained mass.
Only the sectors of mass at least one half are needed. -/
theorem GaussianCurve.decaying_rate (hu : GaussianCurve u T c C a A)
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (hq : SolvesCutoff W u T)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hl : 0 < l)
    (hp : ∀ (R : ℝ), 1/2 ≤ retained (lowEnergy R n) (tensorDensity (u 0)) →
      ∀ t ∈ Icc 0 T, ∀ k : Fin n,
      let y := (particleForm hn hw).flow t (hu.initial.portion R n)
      production W y (u t) k ≤ K*B*exp (-l*B*t) *
        (normalizedEntropy y (tensorDensity (u t))+(n:ℝ)⁻¹)) :
    let y := hu.initial.boundedFlow hn hw T
    EntropyPair y (tensorDensity (u T)) ∧ normalizedEntropy y (tensorDensity (u T)) ≤
      (n:ℝ)⁻¹ * (exp (K/l)-1) := by
  let p := (n:ℝ)⁻¹
  let D := exp (K/l)
  let Z := fun m : ℕ => retained (lowEnergy m n) (tensorDensity (u 0))
  let B' := fun m => (p * (-log (Z m)) + p) * D - p
  have hm : Tendsto Z atTop (𝓝 1) := hu.initial.retained_one hn
  have hb : Tendsto B' atTop (𝓝 (p*(D-1))) := by
    simpa only [log_one,neg_zero,mul_zero,zero_add,mul_sub,mul_one] using
      (((((hm.log one_ne_zero).neg.const_mul p).add_const p).mul_const D).sub_const p)
  have ht := right_mem_Icc.mpr hu.time
  have h₀ := left_mem_Icc.mpr hu.time
  refine entropy_strong_limit (Q := fun _ => tensorDensity (u T)) hn
    (hu.initial.portion_flow_limit hn hw T) (ae_of_all _ fun _ => tendsto_const_nhds)
    (hu.initial.bounded_law hn hw hu.time).mass (tensorDensity_mass_one (hu.density T ht).mass)
    (ae_of_all _ (tensorDensity_pos (hu.density T ht).pos)) ?_ hb
  filter_upwards [hm.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with m hm'
  have hz : 0 < Z m := lt_of_lt_of_le (by norm_num) hm'
  have hs := lowEnergy_sector m n
  have hx := hu.initial.portion_law (hu.density 0 h₀) (hu.bounds 0 h₀) hz
  have he := conditioned_entropy hz (tensorDensity_pos (hu.density 0 h₀).pos)
    (hu.initial.portion_ae m n)
  refine ⟨(hx.flow hs hn hw hu.time).entropy hs (hu.density T ht) (hu.bounds T ht),?_⟩
  have h := hx.decaying_balance hs hn hw hu hq hK hB hl (hp m hm')
  rw [he] at h
  exact le_sub_iff_add_le.mpr h

end FengWangKac.Boltzmann
