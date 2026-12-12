# Official-source spot-check (2026-12-12) — Krisdika SearchLaw SPA

Method: rendered the official OCS document in a real browser
(https://searchlaw.ocs.go.th/council-of-state/#/public/doc/Qko1NGNVa1FhMG9hTTNGcU9sTGxydz09,
found via https://www.ocs.go.th/searchlaw searching ประมวลกฎหมายแพ่งและพาณิชย์;
the SPA renders full structured law text in-browser — plain HTTP fetch only
sees the Angular shell). Excerpts below are verbatim `document.body.innerText`
slices captured 2026-12-12. This is the official *consolidated* OCS text, one
level below the Royal Gazette PDF itself.

## Verdicts

| Check | Official Krisdika | Mirror (v2) | 2021 CSV (v1) | Verdict |
|---|---|---|---|---|
| §7 interest rate | ร้อยละสามต่อปี +วรรคสอง review mechanism | same as official | ร้อยละเจ็ดครึ่งต่อปี | **Amendment real**; v1 stale |
| §224 default interest | rate per §7 +2%/year | same as official | ร้อยละเจ็ดกึ่งต่อปี | **Amendment real** |
| §43 domicile | คู่สมรส terminology | same as official | สามี/ภริยา terminology | **Amendment real** |
| §1240/1 | exists (merger meetings) | exists | absent | **Real inserted section** |
| §383 text | ถ้าเบี้ยปรับที่ริบนั้นสูงเกินส่วน… under มาตรา ๓๘๓ | same (as §383) | same text under id 283 | v1 id mislabel confirmed |
| §798 header | **มาตรา ๗๙๘** (correct) | มาตร 798 (typo) | มาตร ๗๙๘ (typo) | Typo is in both secondary sources, **not** in official text |
| §193/14(1) | ลูกหนี้รับสภาพหนี้ต่อเจ้าหนี้…โดยทำเป็นหนังสือ | same | same | Prescription quotes anchored correctly |

## Excerpts (verbatim)

§7: "มาตรา ๗[3] ถ้าจะต้องเสียดอกเบี้ยแก่กันและมิได้กำหนดอัตราดอกเบี้ยไว้โดยนิติกรรมหรือโดยบทกฎหมายอันชัดแจ้ง ให้ใช้อัตราร้อยละสามต่อปี"

§224: "มาตรา ๒๒๔[7] หนี้เงินนั้น ให้คิดดอกเบี้ยในระหว่างเวลาผิดนัดในอัตราที่กำหนดตามมาตรา ๗ บวกด้วยอัตราเพิ่มร้อยละสองต่อปี …"

§43: "มาตรา ๔๓[4] ภูมิลำเนาของคู่สมรส ได้แก่ถิ่นที่อยู่ที่คู่สมรสอยู่กินด้วยกันฉันคู่สมรส …"

§798: "มาตรา ๗๙๘ กิจการอันใดท่านบังคับไว้โดยกฎหมายว่าต้องทำเป็นหนังสือ การตั้งตัวแทนเพื่อกิจการอันนั้นก็ต้องทำเป็นหนังสือด้วย"

§383: "มาตรา ๓๘๓ ถ้าเบี้ยปรับที่ริบนั้นสูงเกินส่วน ศาลจะลดลงเป็นจำนวนพอสมควรก็ได้ …"

§1240/1: "มาตรา ๑๒๔๐/๑[95] เมื่อได้ดำเนินการตามมาตรา ๑๒๓๙ และมาตรา ๑๒๔๐ แล้ว ให้กรรมการบริษัทที่จะควบรวมเรียกประชุมผู้ถือหุ้น …"

§193/14: "มาตรา ๑๙๓/๑๔ อายุความย่อมสะดุดหยุดลงในกรณีดังต่อไปนี้ (๑) ลูกหนี้รับสภาพหนี้ต่อเจ้าหนี้ตามสิทธิเรียกร้องโดยทำเป็นหนังสือรับสภาพหนี้ให้ ชำระหนี้ให้บางส่วน ชำระดอกเบี้ย ให้ประกัน …"

§15 (control): "มาตรา ๑๕ สภาพบุคคลย่อมเริ่มแต่เมื่อคลอดแล้วอยู่รอดเป็นทารกและสิ้นสุดลงเมื่อตาย / ทารกในครรภ์มารดาก็สามารถมีสิทธิต่าง ๆ ได้ หากว่าภายหลังคลอดแล้วอยู่รอดเป็นทารก" — matches v1/v2.

## Implications

- The 116 "substantive" mirror-vs-2021 diffs are, for every sampled case, genuine post-2021 amendments — the mirror tracks current law and the 2021 CSV is stale outside Book I.
- Fault-linter finding "CCC §798/§1748 header_missing" is a *secondary-source artifact* (both CSV and mirror carry the typo); the section header is correct officially. §1748 not directly re-checked here.
- Next corpus upgrade path (when needed): capture the full official text from this SPA (628k chars rendered) as corpus v3, replacing the mirror — the browser route is proven.