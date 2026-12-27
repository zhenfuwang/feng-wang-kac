import FengWangKac.BoltzmannSphereBounds
import FengWangKac.BoltzmannRepresentative

/-! # Hard spheres with the normalized full-sphere angular measure -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}

/-- The two hard-sphere rates for every admissible choice of the Gaussian bounds.
All three constants are chosen before the particle count. -/
theorem hard_spheres (h : GaussianBoundsAE u c C a A)
    (hq : ∀ T, 0 ≤ T → SolvesCutoff (full hardSphere 1) u T)
    (hr : ExponentialRelaxation u g d M l L D δ)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) :
    ∃ K > (0:ℝ), ∃ P > (0:ℝ), ∃ r > (0:ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ X : ℝ → State n, LocalSolution (full hardSphere 1) (u 0) C a X ∧
        SphereRates s K P r X u ∧
        ∀ Y : ℝ → State n, ∀ C' a', 0 < a' → LocalSolution (full hardSphere 1) (u 0) C' a' Y →
          ∀ t, 0 ≤ t → X t = Y t := by
  let v := boundedRepresentative u c C a A
  have hu : GlobalReference (full hardSphere 1) v c C a A :=
    h.reference hq hardSphere_cutoff zero_lt_one le_rfl
  have hv : ExponentialRelaxation v g d M l L D δ :=
    hr.congr (fun _ ht => h.eq_ae ht)
  let K := hardConstant hardSphere 1 c C a A s
  let P := relaxationFactor c C a A d M l L D
  have hK : 0 < K := hu.initial_bounds.hardConstant_pos hardSphere_cutoff 1 s
  have hP : 0 < P := zero_lt_one.trans_le (hv.factor_one hu.initial_bounds)
  refine ⟨K,hK,P*K+P,add_pos (mul_pos hP hK) hP,sphereDecay s K δ,
    sphereDecay_pos hs hs' hK hr.rate,fun n hn => ?_⟩
  have hf := (hu.curve 0 le_rfl).initial
  have hl := hard_local hardSphere_cutoff zero_lt_one
  have hx := hl.solution hn hf
  have hX := hx.congr (h.eq_ae le_rfl).symm
  have hh := hx.uniform_hard hu hv hardSphere_cutoff hn hs hs' ha
  exact ⟨_,hX,hh.congr (fun _ ht => (h.eq_ae ht).symm),
    fun _ _ _ ha' hY _ ht => hX.unique hY h.decay ha' hl hn ht⟩

/-- With the initial lower bound and the continuum estimates cited in Section 4,
some strictly positive power always works. -/
theorem SphereEvolution.rates (hu : SphereEvolution u E)
    (h : SphereEnvelopes u c₀ A₀ c₁ A₁ C a) (hr : ExponentialRelaxation u g d M l L D δ) :
    ∃ s > (0:ℝ), 2*s ≤ 1 ∧ s < a / sphereExponent A₀ A₁ ∧ 0 < kappa s ∧
      ∃ K > (0:ℝ), ∃ P > (0:ℝ), ∃ r > (0:ℝ), ∀ n : ℕ, 2 ≤ n →
        ∃ X : ℝ → State n, LocalSolution (full hardSphere 1) (u 0) C a X ∧
          SphereRates s K P r X u := by
  have hh := hu.gaussian h
  let q := a / sphereExponent A₀ A₁
  let s := min (1/2) (q/2)
  have hq : 0 < q := div_pos hh.decay hh.exponent
  have hs : 0 < s := lt_min (by norm_num) (half_pos hq)
  have hs' : 2*s ≤ 1 := by linarith only [show s ≤ 1/2 from min_le_left _ _]
  have ha : s < q := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hq)
  obtain ⟨K,hK,P,hP,r,hR,h₀⟩ := hard_spheres hh hu.equation hr hs hs' ha
  refine ⟨s,hs,hs',ha,kappa_pos hs (by linarith),K,hK,P,hP,r,hR,fun n hn => ?_⟩
  obtain ⟨X,hX,hx,_⟩ := h₀ n hn
  exact ⟨X,hX,hx⟩

end FengWangKac.Boltzmann
