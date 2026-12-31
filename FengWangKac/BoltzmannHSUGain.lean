import FengWangKac.BoltzmannHSUSector

/-! # A gain estimate with arbitrarily small coefficient on the supremum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

variable {h k : Encounter → ℝ}

theorem Cost.mono (hh : Cost h B) (hm : Measurable k) (hp : ∀ p, 0 ≤ k p)
    (hle : ∀ p, k p ≤ h p) : Cost k B := by
  have hi := hh.int.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_of_nonneg (hp p)).trans_le (hle p))
  exact ⟨hm,hp,hi,(integral_mono hi hh.int hle).trans hh.bound⟩

theorem Cost.enlarge (hh : Cost h B) (hle : B ≤ L) : Cost h L :=
  ⟨hh.meas,hh.pos,hh.int,hh.bound.trans hle⟩

def charge (δ : ℝ) := 2/δ * (2 + 2/δ)^3

theorem charge_pos (hδ : 0 < δ) : 0 < charge δ := by unfold charge; positivity

def sectorRate (v : Velocity) (δ K : ℝ) (h : Encounter → ℝ) (p : Encounter) :=
  K * (2/δ) * (1+‖v‖) * spread v δ h p

theorem Cost.sectorRate (hh : Cost h B) (v : Velocity) (hδ : 0 < δ) (hK : 0 ≤ K) :
    Cost (HSU.sectorRate v δ K h) ((1+‖v‖) * (K * charge δ * B)) := by
  refine ((hh.spread v hδ).mul
    (by positivity : 0 ≤ K * (2/δ) * (1+‖v‖))).enlarge (le_of_eq ?_)
  unfold charge
  ring

def blast (v : Velocity) (g : Velocity → ℝ) (p : Encounter) :=
  speed (v,p.1) * g (partner v p.1 (-p.2)) * g (partner v p.1 p.2)

theorem blast_meas (v : Velocity) (hg : Finite g) : Measurable (blast v g) :=
  ((continuous_speed.measurable.comp (measurable_const.prodMk measurable_fst)).mul
    (hg.meas.comp ((partner_meas v).comp reverse_preserving.measurable))).mul
      (hg.meas.comp (partner_meas v))

theorem blast_pos (v : Velocity) (hg : Finite g) (p : Encounter) : 0 ≤ blast v g p :=
  mul_nonneg (mul_nonneg (speed_nonneg _) (hg.pos _)) (hg.pos _)

theorem blast_reverse (v : Velocity) (g : Velocity → ℝ) (w : Velocity) (σ : Direction) :
    blast v g (w,-σ) = blast v g (w,σ) := by simp only [blast,neg_neg]; ring

theorem blast_sector (hg : Finite g) (hδ : 0 < δ) (hc : δ ≤ 1 + cosine (v,w) σ)
    (hk : g (partner v w (-σ)) ≤ K)
    (hh : line g (partner v w σ) ≤ h (partner v w σ,σ)) :
    blast v g (w,σ) ≤ sectorRate v δ K h (w,σ) := by
  have hK := (hg.pos _).trans hk
  unfold sectorRate
  rw [spread_eq _ hc]
  let y := partner v w σ
  calc
    _ ≤ (2/δ * (1+‖v‖) * (1+‖y‖)) * K * g y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (gap_speed hδ v w σ hc) hk (hg.pos _) (by positivity)) (hg.pos y)
    _ = K * (2/δ) * (1+‖v‖) * line g y := by unfold line; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem blast_one_side (hg : Finite g) (hM : ∀ v, g v ≤ M)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ cosine (v,w) σ) (K : ℝ) :
    blast v g (w,σ) ≤ sectorRate v 1 K (wide g) (w,σ) ∨
    blast v g (w,σ) ≤ sectorRate v 1 M (narrow v δ g) (w,σ) ∨
    blast v g (w,σ) ≤ sectorRate v δ M (wide (trunc K g)) (w,-σ) := by
  have hc₁ : 1 ≤ 1 + cosine (v,w) σ := le_add_of_nonneg_right hc
  rcases le_total (g (partner v w (-σ))) K with hk|hk
  · exact Or.inl (blast_sector hg zero_lt_one hc₁ hk le_rfl)
  right
  rcases le_total (cosine (v,w) σ) (1-δ) with h|h
  · right
    rw [← blast_reverse]
    apply blast_sector hg hδ.1 _ (hM _)
    · simp only [wide,line,trunc,if_pos hk]
      exact le_rfl
    rw [cosine_neg]
    linarith only [h]
  left
  rcases (speed_nonneg (v,w)).eq_or_lt with hr|hr
  · simp only [blast,← hr,zero_mul]
    have hpos := (hg.pos v).trans (hM v)
    rw [sectorRate,spread_eq _ hc₁,narrow]
    exact mul_nonneg (by positivity) (mul_nonneg (hg.line_pos _) (rim_bound _ _).1)
  apply blast_sector hg zero_lt_one hc₁ (hM _)
  rw [narrow,rim,if_pos (gap_cap hδ.2 v w σ hr h),mul_one]

theorem Cost.or_le (hh : Cost h B) (hk : Cost k R) {p : Encounter}
    (hle : x ≤ h p ∨ x ≤ k p) : x ≤ h p + k p :=
  hle.elim (fun hi => hi.trans (le_add_of_nonneg_right (hk.pos _)))
    (fun hi => hi.trans (le_add_of_nonneg_left (hh.pos _)))

theorem blast_both (hg : Finite g) (hh : Cost h B) (v : Velocity)
    (half : ∀ w σ, 0 ≤ cosine (v,w) σ → blast v g (w,σ) ≤ h (w,σ)) :
    Cost (blast v g) (2*B) := by
  rw [two_mul]
  apply (hh.add hh.reverse).mono (blast_meas v hg) (blast_pos v hg)
  rintro ⟨w,σ⟩
  apply hh.or_le hh.reverse
  rcases le_total 0 (cosine (v,w) σ) with hc|hc
  · exact Or.inl (half w σ hc)
  right
  rw [← blast_reverse]
  exact half w (-σ) (by rw [cosine_neg]; exact neg_nonneg.mpr hc)

theorem blast_cost (hg : Finite g) (hM : ∀ v, g v ≤ M) (hB : (∫ w, line g w) ≤ B)
    (hK : 0 ≤ K) (hε : (∫ w, line (trunc K g) w) ≤ ε)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hη : 0 ≤ η)
    (hc : ∀ e : Direction, (∫ σ, rim δ (dot e σ) ∂surface) ≤ η) (v : Velocity) :
    Cost (blast v g) (2 * (1+‖v‖) * (K * charge 1 * (4*π*B) +
      M * (charge 1 * (η*B) + charge δ * (4*π*ε)))) := by
  have hm := (hg.pos v).trans (hM v)
  have h₀ := (wide_cost hg hB).sectorRate v zero_lt_one hK
  have h₁ := (narrow_cost v hg hB hη hc).sectorRate v zero_lt_one hm
  have h₂ := ((wide_cost (hg.trunc K) hε).sectorRate v hδ.1 hm).reverse
  refine (blast_both hg (h₀.add (h₁.add h₂)) v ?_).enlarge (le_of_eq (by ring))
  intro w σ hs
  apply h₀.or_le (h₁.add h₂)
  exact (blast_one_side hg hM hδ hs K).imp_right (fun h => h₁.or_le h₂ h)

/-- Once the linear moments of the densities are bounded, the tolerance on
their high-density tails can be chosen before selecting a common truncation. -/
theorem small_gain (hB : 0 < B) (hc : 0 < c) :
    ∃ ε > (0:ℝ), ∀ K > (0:ℝ), ∃ D > (0:ℝ), ∀ g M,
      Finite g → (∀ v, g v ≤ M) → (∫ w, line g w) ≤ B →
      (∫ w, line (trunc K g) w) ≤ ε → ∀ v,
      Cost (blast v g) ((4*π) * (1+‖v‖) * (D + c*M)) := by
  have hQ := charge_pos zero_lt_one
  let η := π*c / (charge 1 * B)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hcap⟩ := tiny_caps hη
  have hR := charge_pos hδ.1
  let ε := c / (4 * charge δ)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,fun K hK => ⟨2*K*charge 1*B,by positivity,?_⟩⟩
  intro g M hg hM hi ht v
  refine (blast_cost hg hM hi hK.le ht hδ hη.le hcap v).enlarge (le_of_eq ?_)
  have h₁ : charge 1 * (η * B) = π*c := by unfold η; field_simp
  have h₂ : charge δ * (4*π*ε) = π*c := by unfold ε; field_simp
  rw [h₁,h₂]
  ring

end FengWangKac.Boltzmann.HSU
