import FengWangKac.ItoIntegrates

/-! # Closedness for local mean-square fields and pointwise process limits -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

theorem MaxFamily.limit_pair [IsFiniteMeasure Q] (h : MaxFamily Q ℱ S)
    {P : ℕ → Pair Ω E} (hp : ∀ n, P n ∈ S) (hu : FiniteEnergy Q p.1)
    (hf : ∀ T, 0 ≤ T → Tendsto (fun n => error Q T (P n).1 p.1) atTop (𝓝 0))
    (hm : Process ℱ p.2) (he : AtTimes Q (fun n => (P n).2) p.2) : p ∈ S := by
  have ha (n : ℕ) : ∃ k : ℕ, n ≤ k ∧ error Q n (P k).1 p.1 < speed n :=
    ((eventually_ge_atTop n).and
      ((hf n (Nat.cast_nonneg _)).eventually (gt_mem_nhds (speed_pos n)))).exists
  choose k hk hb using ha
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  refine h.closed (P := P ∘ k) (fun n => hp _) hu ⟨1,zero_le_one,?_⟩ hm ?_
  · intro T _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn
    rw [one_mul]
    have hi := ((h.sound (hp (k n))).field.sub hu).integrable n (Nat.cast_nonneg _)
    exact (integral_mono_measure (window_mono Q le_rfl hn)
      (ae_of_all _ fun _ => sq_nonneg _) hi).trans (hb n).le
  intro t ht'
  filter_upwards [he t ht'] with x hx
  exact hx.comp ht

end FengWangKac.Ito
