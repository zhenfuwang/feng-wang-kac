import FengWangKac.BoltzmannHSLxkBellman

/-! # Comparison with deterministic controls in each finite projection -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable {P : Game A} {q : Localizer m r}

variable [Nonempty H] (X : Cloud A Ω P.T C)
variable (hq : ∀ s ∈ Icc 0 P.T, X.Evolves (q.avg (P.value s)))

include hq in
theorem Cloud.mollified :
    X.target P q P.T ≤ X.target P q 0 + P.T*(P.M*r + P.η*C) := by
  have hh (ε : ℝ) (hε : 0 < ε) :
      X.target P q P.T ≤ X.target P q 0 + P.T*(P.M*r + 2*ε + (P.η+ε)*C) := by
    refine compare_right _ P.horizon (fun _ ht => X.minorant hq ht) ?_
    intro s hs
    have hs' : s ∈ Icc 0 P.T := ⟨hs.1,hs.2.le⟩
    obtain ⟨δ,hδ,hm⟩ := X.target_step (q := q) hs' hε
    have hu := hq s hs'
    have hb := drift_growth hs.1 hs.2 (hu.derivative s hs.1) (hu.continuous s hs.1) hε
    filter_upwards [hb,Ioo_mem_nhdsGT (show s < s+δ by linarith)] with t he ht
    have ha := hm t he.1 (by linarith [ht.2])
    change _ ≤ X.test (q.avg (P.value s)) s + _
    linarith [he.2]
  have hc : Continuous (fun ε => X.target P q 0 + P.T*(P.M*r + 2*ε + (P.η+ε)*C)) :=
    by fun_prop
  simpa using ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), X.target P q P.T ≤
      X.target P q 0 + P.T*(P.M*r + 2*ε + (P.η+ε)*C)
      from mem_of_superset self_mem_nhdsWithin fun _ h => hh _ h)

include hq in
theorem Cloud.approximate (h0 : ∀ᵐ ω ∂X.μ 0, X.Y 0 ω = y) :
    X.test P.G P.T ≤ P.value 0 y + 2*P.lip*r + P.T*(P.M*r+P.η*C) := by
  have hz : X.target P q 0 = q.avg (P.value 0) y := by
    unfold target test
    have he : (fun ω => q.avg (P.value 0) (X.Y 0 ω)) =ᵐ[X.μ 0]
        (fun _ => q.avg (P.value 0) y) := by
      filter_upwards [h0] with ω hω
      rw [hω]
    rw [integral_congr_ae he]
    simp
  have ht : P.T ∈ Icc 0 P.T := ⟨P.horizon, le_rfl⟩
  have hv := P.value_cont ht
  have he : P.value P.T = P.G := funext P.value_end
  have hend : X.test P.G P.T ≤ X.target P q P.T + P.lip*r := by
    have hi := X.test_int ht (q.avg_sm hv).continuous
    calc
      X.test P.G P.T ≤ ∫ ω, q.avg (P.value P.T) (X.Y P.T ω) + P.lip*r ∂X.μ P.T := by
        refine integral_mono (X.test_int ht (he ▸ hv)) (hi.add (integrable_const _)) fun ω => ?_
        have hl := abs_le.mp (P.avg_close q ht (X.Y P.T ω))
        change P.G _ ≤ _
        conv_lhs => rw [← he]
        linarith
      _ = _ := by rw [integral_add hi (integrable_const _)]; simp [target,test]
  have hh := X.mollified hq
  rw [hz] at hh
  linarith [(abs_le.mp (P.avg_close q ⟨le_rfl,P.horizon⟩ y)).2]

end Transport
end FengWangKac.Boltzmann
