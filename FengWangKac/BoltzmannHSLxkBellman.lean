import FengWangKac.BoltzmannHSLxkCloud

/-! # A projection inequality for the averaged Bellman value -/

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

def Cloud.target (P : Game A) (X : Cloud A Ω P.T C) (q : Localizer m r) (s : ℝ) :=
  X.test (q.avg (P.value s)) s

include hq in
theorem Cloud.minorant (ht : t ∈ Icc 0 P.T) :
    ∃ g : ℝ → ℝ, ContinuousWithinAt g (Icc 0 P.T) t ∧
      g t = X.target P q t ∧ ∀ s ∈ Icc 0 t, g s ≤ X.target P q s := by
  obtain ⟨R,_,hr⟩ := A.bound
  let h := Classical.arbitrary H
  let D := P.lip*‖A.drift h‖ + P.M *
    (R + ‖A.obs h‖+r+2*P.T*‖A.drift h‖) + P.η * A.cost h
  refine ⟨fun s => X.test (q.avg (P.value t)) s - (t-s)*D,
    ((hq _ ht).derivative t ht.1).continuousWithinAt.mono (fun _ h => h.1) |>.sub
      ((show Continuous (fun s => (t-s)*D) by fun_prop).continuousWithinAt),by simp [target],?_⟩
  intro s hs
  have hs' : s ∈ Icc 0 P.T := ⟨hs.1,hs.2.trans ht.2⟩
  rw [sub_le_iff_le_add]
  have hi := X.test_int hs' (q.avg_sm (P.value_cont hs')).continuous
  unfold target test
  calc
    _ ≤ ∫ ω, q.avg (P.value s) (X.Y s ω) + (t-s)*D ∂X.μ s := by
      refine integral_mono_ae (X.test_int hs' (q.avg_sm (P.value_cont ht)).continuous)
        (hi.add (integrable_const _)) ?_
      filter_upwards [X.obs_bound hs' hr] with ω hω
      exact P.avg_left q h hs' ⟨hs.2,ht.2⟩ _ hω
    _ = _ := by rw [integral_add hi (integrable_const _)]; simp

theorem Cloud.target_step (hs : s ∈ Icc 0 P.T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc s P.T, t - s ≤ δ → X.target P q t ≤
      X.test (q.avg (P.value s)) t +
      (t-s)*(P.M*r + ε + (P.η+ε)*C - X.response (q.avg (P.value s)) t) := by
  obtain ⟨δ,hδ,hb⟩ := P.direction q hs hε
  refine ⟨δ,hδ,fun t ht hm => ?_⟩
  have ht' : t ∈ Icc 0 P.T := ⟨hs.1.trans ht.1,ht.2⟩
  obtain ⟨c,hc,hle,hl⟩ := X.lift t ht'
  have hv := q.avg_sm (P.value_cont hs)
  have hd := X.response_int ht' hv
  have hi := X.test_int ht' hv.continuous
  have he : Integrable (fun ω => P.M*r+ε+(P.η+ε)*c ω) (X.μ t) :=
    (integrable_const _).add (hc.const_mul _)
  have he' : Integrable (fun ω => P.M*r+ε+(P.η+ε)*c ω -
      fderiv ℝ (q.avg (P.value s)) (X.Y t ω) (X.B t ω)) (X.μ t) := he.sub hd
  have hp := add_nonneg P.budget hε.le
  have hts := sub_nonneg.mpr ht.1
  calc
    X.target P q t ≤ ∫ ω, q.avg (P.value s) (X.Y t ω) +
        (t-s)*(P.M*r + ε + (P.η+ε)*c ω -
          fderiv ℝ (q.avg (P.value s)) (X.Y t ω) (X.B t ω)) ∂X.μ t := by
      refine integral_mono_ae (X.test_int ht' (q.avg_sm (P.value_cont ht')).continuous)
        (hi.add ((he.sub hd).const_mul (t-s))) ?_
      filter_upwards [hl] with ω hω
      obtain ⟨h,hy,hb',hc'⟩ := hω
      rw [hy,hb']
      exact (hb t ht hm h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' hp)) le_rfl) hts))
    _ ≤ _ := by
      rw [integral_add hi (he'.const_mul _),integral_const_mul,
        integral_sub he hd,integral_add (integrable_const _) (hc.const_mul _),
        integral_const_mul,integral_const]
      simp
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hp)) le_rfl) hts)

end Transport
end FengWangKac.Boltzmann
