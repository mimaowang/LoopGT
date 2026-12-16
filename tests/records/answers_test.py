"""Tests for loopgt.records.answers: which questions a claim's reviews say
that it answers."""

import unittest

from loopgt.records import answers

_END = 'SIGNIFICANCE: SUBSTANTIVE\nVERDICT: APPROVE\n'


class StatedTest(unittest.TestCase):
    """The lines before the grade of a review."""

    def test_the_lines_before_the_grade_name_questions(self):
        text = ('Fine.\n\nANSWERS: first_one full\n'
                'ANSWERS: `other` part\n\n' + _END)
        self.assertEqual(answers.stated(text), {
            'first_one': 'full',
            'other': 'part'
        })

    def test_a_review_may_name_none_or_not_say(self):
        for text, found in (
            ('Fine.\n\nANSWERS: none\n' + _END, {}),
            ('Fine.\n\n' + _END, None),
            ('', None),
            (_END, None),
                # Only the lines that end the review count.
            ('ANSWERS: first_one full\n\nFine.\n\n' + _END, None),
            ('ANSWERS: first_one full\nVERDICT: APPROVE\n', None),
        ):
            with self.subTest(text=text):
                self.assertEqual(answers.stated(text), found)

    def test_a_line_of_another_form_names_no_question(self):
        for line in ('first_one', 'first_one fully', 'first_one full | part',
                     'First-One full', 'first_one full, I think'):
            with self.subTest(line=line):
                self.assertEqual(answers.stated(f'ANSWERS: {line}\n{_END}'), {})

    def test_lines_that_differ_on_a_question_say_part(self):
        for lines in (('full', 'part'), ('part', 'full')):
            text = ''.join(f'ANSWERS: first_one {how}\n' for how in lines)
            self.assertEqual(answers.stated(text + _END), {'first_one': 'part'})


class InFullTest(unittest.TestCase):
    """What every review of a claim says that it answers in full."""

    def test_every_review_says_full(self):
        first = f'ANSWERS: a full\nANSWERS: b full\nANSWERS: c part\n{_END}'
        second = f'ANSWERS: b full\nANSWERS: c full\nANSWERS: a part\n{_END}'
        self.assertEqual(answers.in_full([first]), ['a', 'b'])
        self.assertEqual(answers.in_full([first, second]), ['b'])
        self.assertEqual(answers.in_full([first, _END]), [])
        self.assertEqual(answers.in_full([_END]), [])
        self.assertEqual(answers.in_full([]), [])


if __name__ == '__main__':
    unittest.main()
