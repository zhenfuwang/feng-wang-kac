import FengWangKac.BoltzmannHSEjDistance

/-! # Stability under a change of kinetic exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ γ' ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay


/-- A residual at the reference density suffices even when the two equations
have different kinetic exponents. -/
theorem kato_forced (hb : b.Folded) (hγ : VerySoft γ) (hγ' : VerySoft γ')
    (hf : Second (2*4) f L) (hg : Second (2*4) g M) (hn : ∀ v, 0 ≤ f v)
    (hm : MixedBound (full b γ) g K) (hp : SignTest (f-g) ψ)
    (he : velocityL1 (collision (full b γ) g g) (collision (full b γ') g g) ≤ ε) :
    (∫ v, ψ v * (collision (full b γ) f f v - collision (full b γ') g g v)) ≤
      K * velocityL1 f g + ε := by
  have hi := hf.collision_int hf hb hγ (fun _ => le_rfl) le_rfl
  have hj := hg.collision_int hg hb hγ (fun _ => le_rfl) le_rfl
  have hk := hg.collision_int hg hb hγ' (fun _ => le_rfl) le_rfl
  have ht := (hi.sub' hj).bdd_mul hp.meas.aestronglyMeasurable ⟨1,hp.bound⟩
  have hs := (hi.sub' hk).bdd_mul hp.meas.aestronglyMeasurable ⟨1,hp.bound⟩
  have hr := (hj.sub' hk).abs
  refine le_trans ?_ (add_le_add (kato hb hγ hf hg hn hm hp) he)
  rw [velocityL1,← integral_add ht hr]
  refine integral_mono hs (ht.add hr) (fun v => ?_)
  have := hp.le v (collision (full b γ) g g v - collision (full b γ') g g v)
  linarith

/-- Stability estimate with uniform forcing. The mixed bound involves only
the reference path, measured with the exponent of the perturbed equation. -/
theorem Path.forced (hu : Path b γ u T L) (hq : Path b γ' q T M)
    (hb : b.Folded) (hγ : VerySoft γ) (hγ' : VerySoft γ') (hk : 0 ≤ K)
    (hm : ∀ t ∈ Icc 0 T, MixedBound (full b γ) (q t) K) (hε : 0 ≤ ε)
    (hf : ∀ t ∈ Icc 0 T, velocityL1 (collision (full b γ) (q t) (q t))
      (collision (full b γ') (q t) (q t)) ≤ ε) :
    velocityL1 (u T) (q T) ≤ (velocityL1 (u 0) (q 0) + ε*T)*exp (K*T) := by
  have hi (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (forcedIntegral b γ γ' u q T) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (forced_integrable hu hq hb hγ hγ' t).integral_prod_left
  let y (t : ℝ) := velocityL1 (u t) (q t) + ε*(T-t)
  have hle (t : ℝ) (ht : t ∈ Icc 0 T) : velocityL1 (u t) (q t) ≤ y t :=
    le_add_of_nonneg_right (mul_nonneg hε (sub_nonneg.mpr ht.2))
  refine (hle T (right_mem_Icc.mpr hu.time)).trans (integral_gronwall (y := y)
    (g := fun t => forcedIntegral b γ γ' u q T t - ε) hu.time hk
    ((hi T hu.time).sub intervalIntegrable_const)
    (fun t ht => (velocityL1_nonneg _ _).trans (hle t ht)) ?_ ?_)
  · intro t ht
    unfold y
    rw [forced_distance hu hq hb hγ hγ' ht,
      intervalIntegral.integral_sub (hi t ht.1) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := T))] with t ht
  have ht' := Ioc_subset_Icc_self ht
  have hu' := hu.second t ht'
  have hq' := hq.second t ht'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hle t ht') hk)
  rw [sub_le_iff_le_add]
  simp only [forcedIntegral,forcedRate,rhs,freeze_eq u ht',freeze_eq q ht']
  exact kato_forced hb hγ hγ' hu' hq' (hu.nonneg t ht') (hm t ht')
    (sign_test (hu'.continuous.measurable.sub hq'.continuous.measurable)) (hf t ht')

end Appendix

end FengWangKac.Boltzmann
